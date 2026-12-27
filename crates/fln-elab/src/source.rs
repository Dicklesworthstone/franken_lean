//! Bidirectional elaboration of the native source subset.
//!
//! Syntax drives one private elaboration transaction. Applications insert typed
//! implicit metavariables; argument and expected-result types generate ordinary
//! unification equations. Only fully instantiated candidates leave this module.
//! The caller still owns final kernel checking and declaration publication.

mod anonymous_ctor;
pub use anonymous_ctor::AnonymousCtorError;
mod application;
mod binders;
mod calc;
mod cdot;
mod character;
mod codegen;
mod coercions;
mod collections;
pub mod computed_fields;
mod deprecated;
pub use deprecated::{
    DeprecatedArgAttribute, DeprecatedAttribute, deprecated_arg_registrations,
    deprecated_registration, deprecation_entry, reducibly_same_type, validate_deprecated_args,
};
pub mod deriving;
pub use deriving::DerivingError;
mod diagnostics;
mod do_notation;
mod dotted_ident;
pub use dotted_ident::DottedIdentError;
mod eliminator;
mod subst;
pub use subst::SubstError;
pub mod scope;
use scope::SourceScope;
pub mod equation_theorems;
mod equations;
pub mod evaluation;
pub mod grind_patterns;
mod header_hygiene;
mod height;
mod inductive;
mod infer;
mod instance_command;
mod instance_name;
mod instances;
mod level_syntax;
mod levels;
mod local_functions;
pub mod matcher;
pub use level_syntax::LevelSyntaxError;
pub mod inspect;
mod matching;
pub use matching::MatchError;
mod numeric;
mod opaque;
mod operators;
mod optional;
mod overload;
pub mod partial;
mod pattern_typing;
mod public_body;
pub use public_body::{
    elaborate_public_definition, is_definition_body, public_definition_header_is_hidden,
};
mod patterns;
mod record;
mod record_terms;
mod recursion;
mod syntax_quot;
pub use recursion::RecursionError;
pub(crate) use recursion::structural_obligation_parameters;
mod reduce;
pub(crate) use reduce::{can_unfold_at_matcher, cleanup_nat_offset_major_in_env};
pub mod size_of;
mod tactics;
pub use tactics::TacticError;
pub(crate) use tactics::{CommonTables, fun_ind_target};

pub(crate) use scope::simp::ReplayAhead;

/// The tables `simp` reads, for [`crate::warm`].
pub(crate) fn simp_tables() -> crate::warm::Installer {
    tactics::SimpKeyCache::hand_over()
}
pub mod trace;

use super::*;
use crate::constraint::unify::{
    UnificationBudget, UnificationDeferred, UnificationError, UnificationReport,
    UnificationTransparency,
};
use crate::on_write::OnWrite;
use fln_core::expr::{FVarId, MVarId};
use fln_core::level::{LMVarId, Level};
use fln_core::options::KVMap;

/// What the pin's refusal of a field-notation receiver prints: the head of the
/// selected function, the receiver's type head, and the receiver in the local
/// context it was elaborated in.
#[derive(Debug, Clone, PartialEq)]
pub struct FieldReceiverRefusal {
    pub function: Expr,
    pub base: Name,
    pub receiver: Expr,
    pub locals: crate::lctx::LocalContext,
}

/// What the pin's `lean.invalidField` diagnostic prints when a field access has no meaning
/// (`resolveLValAux`, vendored `Lean/Elab/App.lean`): the receiver's type is not of the form
/// `C ...`, or `C` has no such field or method.
#[derive(Debug, Clone, PartialEq)]
pub struct InvalidFieldTypeRefusal {
    pub receiver: Expr,
    pub receiver_type: Expr,
    /// The field and the full name nothing declares; `None` when the type has the wrong form.
    pub absent: Option<(Name, Name)>,
    pub locals: crate::lctx::LocalContext,
    pub offset: Option<BytePos>,
    pub lean_message: Option<String>,
}

/// What the pin's `lean.synthInstanceFailed` diagnostic prints when native
/// instance search at `.instances` transparency (vendored
/// `Lean/Meta/SynthInstance.lean:356, 879`) cannot solve a synthetic instance
/// metavariable: the instantiated goal in its local context (vendored
/// `Lean/Elab/Term/TermElabM.lean:1248-1261`), the `(literal, expected_type)`
/// pair when `elabNumLit` created an `OfNat` goal (vendored
/// `Lean/Elab/BuiltinTerm.lean:229-248`), the relative byte offset inside the
/// command, and the delaborated Lean message attached once an `Environment` and
/// `SourceScope` printer are available.
#[derive(Debug, Clone, PartialEq)]
pub struct InstanceSynthesisFailure {
    pub goal: Expr,
    pub locals: crate::lctx::LocalContext,
    pub offset: Option<BytePos>,
    pub numeral: Option<(fln_core::expr::NatLit, Expr)>,
    /// Only the final `Meta.synthInstance` call in `#synth` uses an unnamed
    /// error. Synthetic goals created while elaborating its argument do not.
    pub explicit_synth: bool,
    pub lean_message: Option<String>,
    recovery_goal: Option<MVarId>,
    /// The search was still waiting for an input when elaboration ended, rather than finished
    /// without an answer. The pin can postpone such a goal.
    waiting: bool,
}

/// The pin's explanatory Note appended to `lean.unknownIdentifier` diagnostics
/// when auto-binding was disallowed by options or when a matching private
/// declaration exists in the checked private scope.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum UnknownIdentifierNote {
    AutoImplicitDisabled,
    RelaxedAutoImplicitDisabled,
    PrivateDeclaration {
        imported_from: Option<Name>,
    },
    /// A public declaration of `module`, which this file imports without `public`.
    PrivatelyImported {
        module: Name,
    },
}

#[derive(Debug, Clone, PartialEq)]
pub enum SourceInferenceError {
    NameScope(scope::ScopeError),
    Recursion(recursion::RecursionError),
    Match(matching::MatchError),
    Inductive(crate::inductive::InductiveError),
    Auxiliary(crate::inductive::auxiliaries::AuxiliaryError),
    Deriving(deriving::DerivingError),
    EvaluationPrinting(evaluation::PrintingError),
    UnknownConstant(Name),
    /// Like [`Self::UnknownConstant`], optionally positioned at the syntax node
    /// that named it (relative byte offset within the command) and carrying an
    /// explanatory Note matching the pin.
    UnknownConstantAt {
        name: Name,
        offset: Option<BytePos>,
        note: Option<UnknownIdentifierNote>,
    },
    /// `e.` with nothing after the dot, at the dot (`elabCompletion`).
    DanglingDot(Option<BytePos>),
    /// Explicit quotation metadata cannot be replaced by lookup of its spelling.
    /// Unsupported metadata is a capability boundary, never an alternate resolution.
    PreresolvedReference {
        name: Name,
        feature: &'static str,
    },
    /// An auto-bound implicit's type mentions a binder written after it (the pin's
    /// `addAutoBoundImplicits`, Lean/Elab/Term/TermElabM.lean:2044-2058).
    AutoBoundDependsOnExplicit {
        auto: Name,
        explicit: Name,
    },
    /// More than one interpretation of an overloaded identifier elaborates against
    /// the expected type (the pin's `elabAppAux`), listed in the order it tries them.
    AmbiguousTerm {
        name: Name,
        interpretations: Vec<Name>,
    },
    /// More than one parser alternative elaborates. Distinct syntax readings
    /// remain ambiguous even when they produce definitionally equal terms.
    AmbiguousSyntax {
        alternatives: Vec<usize>,
    },
    /// Every parser alternative has a definite elaboration failure.
    SyntaxChoiceFailed {
        failures: Vec<(usize, String)>,
    },
    /// An alternative cannot yet be accepted or ruled out, so choosing a
    /// different reading would guess at overload resolution.
    SyntaxChoiceUndetermined {
        alternative: usize,
    },
    /// `{}` elaborated both as the empty structure instance and as `∅`; the pin's `choice`
    /// reports the term ambiguous.
    AmbiguousEmptyBraces,
    /// Neither reading of `{}` elaborates: `∅`, then the empty structure instance.
    EmptyBraces(Box<NatDefinitionElabError>, Box<NatDefinitionElabError>),
    /// Every interpretation of an overloaded identifier definitely fails.
    OverloadFailed {
        name: Name,
        failures: Vec<(Name, String)>,
    },
    /// An interpretation of an overloaded identifier could be neither established nor
    /// ruled out here, so none is chosen (`overload.rs`).
    OverloadUndetermined {
        name: Name,
        candidate: Name,
    },
    /// An unknown name with a proper prefix that is itself a constant (`Nat.nope` when `Nat`
    /// exists). The pin reads the rest as a member of that constant and words it
    /// `Unknown constant`, not `Unknown identifier`. Produced only where an error leaves the
    /// elaborator (`crate::with_pin_unknown_name_wording`); inside it every unknown name is
    /// [`Self::UnknownConstant`].
    UnknownMemberConstant(Name),
    /// Like [`Self::UnknownMemberConstant`], positioned at the syntax node that named it
    /// (relative byte offset within the command).
    UnknownMemberConstantAt {
        name: Name,
        offset: BytePos,
    },
    InvalidNamedArgument(Name),
    DuplicateNamedArgument(Name),
    /// Field notation found no parameter whose type has the receiver's head
    /// (vendored `Lean/Elab/App.lean:1786-1794`). The pin's message names the
    /// function, that head and the receiver, so the refusal keeps all three.
    InvalidFieldReceiver(Box<FieldReceiverRefusal>),
    InvalidFieldType(Box<InvalidFieldTypeRefusal>),
    /// Field notation's parameter can be passed neither by position nor by name.
    UnusableFieldParameter(Name),
    LevelSyntax(LevelSyntaxError),
    ExpectedFunction,
    /// Argument processing exhausted a known function telescope, and the
    /// pin's imported `CoeFun` has no active global, scoped or local provider.
    /// Unlike an initially unknown callee, this is the pin's terminal
    /// `synthesizePendingAndNormalizeFunType` refusal, not a postponement.
    FunctionCoercionAbsent,
    ExpectedType,
    RecordTerm(record_terms::RecordTermError),
    Record(crate::records::RecordError),
    TypeObligation(Box<Outcome<Verdict>>),
    /// A completed conversion query refused at elaboration's transparency.
    /// This is not a kernel rejection of the declaration: ordinary admission
    /// may unfold definitions that this query must keep opaque.
    ConversionRefused(Box<Verdict>),
    Tactic(tactics::TacticError),
    ArithmeticInconclusive(Box<fln_core::outcome::Inconclusive>),
    /// `native_decide`'s evaluation gave no answer about the proposition (`crate::native`).
    NativeEvaluation(crate::native::NativeEvaluationError),
    /// `native_decide`'s evaluation stopped before an answer (FL-INV-07).
    NativeEvaluationInconclusive(Box<fln_core::outcome::Inconclusive>),
    /// Imported macro execution retains its diagnostic/nonanswer distinction.
    TacticMacro(crate::tactic_macros::TacticMacroError),
    /// Pattern elaboration can recover from a macro diagnostic and leave a
    /// successful, erroneous interpretation at the pin. It is not evidence
    /// that an overloaded term's interpretation definitely fails.
    PatternMacroDiagnostic {
        declaration: Name,
        message: String,
    },
    /// A generated tree's delayed callee belongs to an enclosing source
    /// argument. Carry only its identity and failure until that checkpoint can
    /// replay the original argument; no generated Syntax escapes its owner.
    OwnedMacroSuspension {
        blocker: MVarId,
        problem: Box<NatDefinitionElabError>,
    },
    UnresolvedHoles {
        count: usize,
    },
    UnresolvedUniverses,
    InstanceSynthesisRequired(Option<Box<InstanceSynthesisFailure>>),
    /// The pin's eliminator elaboration (`elabAsElim`) could not finish; the
    /// text is the pin's own message after "failed to elaborate eliminator, ".
    Eliminator(&'static str),
    /// A compiled declaration applies a recursor the pin's code generator does not
    /// support (`codegen.rs`, bead `franken_lean-z8j.1.6.6`).
    UnsupportedRecursor(Name),
    /// A well-typed Fin numeral pattern needs a lowering this matrix does not
    /// yet preserve, such as a symbolic bound or a changed OfNat dictionary.
    UnsupportedFinLiteralPattern(&'static str),
    /// A valid structure constructor form whose own visibility or parameter
    /// overrides cannot yet be preserved by the native source declaration path.
    UnsupportedRecordConstructor(&'static str),
    /// A generated recOn has no compiled LCNF signature at the pin.
    AuxiliaryNotCompiled(Name),
    /// A surviving executable reference has no compiled implementation.
    NoncomputableDependency(Name),
    /// The root `main` would generate code but its type is not one the pin's compiler runs
    /// (`isValidMainType`, `codegen.rs`). `offset` is the declaration name's byte offset in the
    /// command, where the pin reports the error, when the command spells that name.
    InvalidMainType {
        offset: Option<BytePos>,
    },
    /// Invalid dependency metadata cannot become a suppressed compiler failure.
    NoncomputableJournal(crate::noncomputable::NoncomputableError),
    ExternJournal(crate::externs::ExternError),
    ImplementedByJournal(crate::implemented_by::ImplementedByError),
    ComputedField(crate::computed_fields::ComputedFieldError),
    MacroInlineJournal(crate::macro_inline::MacroInlineError),
    InvalidMacroInlineProvenance,
    InvalidInstanceBinder,
    InstanceRegistry(crate::instances::InstanceRegistryError),
    Symm(crate::symm::SymmRegistryError),
    Ext(crate::ext::ExtRegistryError),
    Congr(crate::congr::CongrRegistryError),
    CustomEliminator(crate::custom_eliminators::CustomEliminatorError),
    GrindPattern(crate::grind_patterns::GrindPatternError),
    Option(scope::options::OptionRefusal),
    SimpSet(scope::simp::SimpSetError),
    /// The protected-declaration journal refused a tag.
    ProtectedJournal(crate::protected_names::ProtectedError),
    /// The deprecation journal refused an entry.
    DeprecationJournal(crate::deprecations::DeprecationError),
    DeprecatedArg(String),
    AuxiliaryJournal(crate::aux_recursors::AuxRecursorError),
    EliminatorTags(crate::eliminator_tags::EliminatorTagError),
    ResourceLimit,
    /// Private inspection stopped at a source boundary; never an admitted declaration.
    ObservationComplete,
    Scope,
    Universe(crate::universe::UniverseInstantiationError),
    Unification(Box<UnificationError>),
    /// `⟨…⟩` could not be expanded (`elabAnonymousCtor`).
    AnonymousCtor(AnonymousCtorError),
    /// `h ▸ e` could not be elaborated (`elabSubst`).
    Subst(SubstError),
    /// `.c` could not be resolved against its expected type (`resolveDottedIdentFn`).
    DottedIdent(DottedIdentError),
    /// A `·` that no parentheses, tuple or ascription scopes (the pin's `elabCDot`).
    CdotOutsideParentheses,
    /// A `do` block whose known expected type reduces to no application, so it names no monad
    /// (`extractMonadInfo`, vendored `Lean/Elab/Do/Basic.lean:741-760`).
    DoExpectedTypeNotMonad,
    /// A term whose type is rigidly not its expected type, with no coercion between them: the
    /// pin's `Type mismatch` (`throwTypeMismatchError`). Only rigid mismatches are reported
    /// here; an undecided one still reaches the kernel (`coercions::rigid_type_mismatch`).
    TypeMismatch {
        actual: String,
        expected: String,
    },
    /// A `mutual` block whose members' headers the pin refuses to combine.
    MutualHeader(MutualHeaderError),
    /// An equation theorem the pin generates on demand that this engine does not
    /// (`equation_theorems`): a capability refusal, not a verdict on the source.
    EquationTheorem(Box<equation_theorems::NotGenerated>),
}

/// The pin's header checks across the members of a `mutual` inductive block
/// (`Lean.Elab.Command`'s `withElaboratedHeaders` and `elabHeaders`, vendored
/// `src/Lean/Elab/MutualInductive.lean`; parameters by `forallTelescopeCompatibleAux`,
/// `src/Lean/Elab/DeclUtil.lean`). Each later member is compared with the first. A
/// member is named as it was written, without its namespace (`shortDeclName`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MutualHeaderError {
    /// `InductiveElabStep1.checkLevelNames`. Each list is the member's universe names as
    /// the pin prints them: its declared `.{…}` names, then the section's `universe`
    /// names, each reversed, because `expandDeclId` conses them on.
    UniverseParameters {
        declaration: Name,
        names: Vec<Name>,
        first: Name,
        first_names: Vec<Name>,
    },
    /// `checkNumParams`, which runs over every member before any parameter is compared.
    ParameterCount {
        declaration: Name,
        count: usize,
        first: Name,
        first_count: usize,
    },
    /// The same parameter carries a different binder annotation.
    BinderAnnotation { parameter: Name },
    /// The same parameter is spelled differently. Exception: two anonymous instance
    /// binders, whose names the pin generates with macro scopes (lean4#4310).
    ParameterNames { found: Name, expected: Name },
}

impl std::fmt::Display for MutualHeaderError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let list = |names: &[Name]| {
            names
                .iter()
                .map(|name| format!("`{}`", name.to_display_string()))
                .collect::<Vec<_>>()
                .join(", ")
        };
        // The pin's words, including its trailing notes.
        match self {
            Self::UniverseParameters {
                declaration,
                names,
                first,
                first_names,
            } => write!(
                f,
                "Universe parameter mismatch in mutually inductive types: `{}` has universe \
                 parameters\n  {}\nbut the preceding declaration `{}` has\n  {}\n\nNote: All \
                 inductive declarations in the same `mutual` block must have the same universe \
                 level parameters",
                declaration.to_display_string(),
                list(names),
                first.to_display_string(),
                list(first_names)
            ),
            Self::ParameterCount {
                declaration,
                count,
                first,
                first_count,
            } => write!(
                f,
                "Invalid mutually inductive types: `{}` has {count} parameter(s), but the \
                 preceding type `{}` has {first_count}\n\nNote: All inductive types declared in \
                 the same `mutual` block must have the same parameters",
                declaration.to_display_string(),
                first.to_display_string()
            ),
            Self::BinderAnnotation { parameter } => write!(
                f,
                "Invalid mutually inductive types: Binder annotations for parameter `{}` must \
                 match",
                parameter.to_display_string()
            ),
            Self::ParameterNames { found, expected } => write!(
                f,
                "Invalid mutually inductive types: Parameter names `{}` and `{}` differ but \
                 were expected to match",
                found.to_display_string(),
                expected.to_display_string()
            ),
        }
    }
}

/// An interpretation as the pin's message names it: a root declaration as `_root_.x`.
fn interpretation_name(name: &Name) -> String {
    if name.parent().is_anonymous() {
        format!("_root_.{}", name.to_display_string())
    } else {
        name.to_display_string()
    }
}

impl SourceInferenceError {
    /// The pin's full `lean.unknownIdentifier` message body, including any
    /// trailing `Note:` paragraph for disabled auto-implicits or inaccessible
    /// private declarations.
    pub fn unknown_identifier_lean_message(&self) -> Option<String> {
        match self {
            Self::UnknownConstant(name) => {
                Some(format!("Unknown identifier `{}`", name.to_display_string()))
            }
            Self::UnknownConstantAt { name, note, .. } => {
                let displayed = name.to_display_string();
                let base = format!("Unknown identifier `{displayed}`");
                Some(match note {
                    None => base,
                    Some(UnknownIdentifierNote::AutoImplicitDisabled) => format!(
                        "{base}\n\nNote: It is not possible to treat `{displayed}` as an implicitly bound variable here because the `autoImplicit` option is set to `Bool.false`."
                    ),
                    Some(UnknownIdentifierNote::RelaxedAutoImplicitDisabled) => format!(
                        "{base}\n\nNote: It is not possible to treat `{displayed}` as an implicitly bound variable here because it has multiple characters while the `relaxedAutoImplicit` option is set to `Bool.false`."
                    ),
                    Some(UnknownIdentifierNote::PrivateDeclaration { imported_from }) => {
                        let owner = imported_from.as_ref().map_or_else(
                            || "the current module".to_owned(),
                            |module| format!("`{}`", module.to_display_string()),
                        );
                        format!(
                            "{base}\n\nNote: A private declaration `{displayed}` (from {owner}) exists but would need to be public to access here."
                        )
                    }
                    Some(UnknownIdentifierNote::PrivatelyImported { module }) => format!(
                        "{base}\n\nNote: A public declaration `{displayed}` exists but is imported privately; consider adding `public import {}`.",
                        module.to_display_string()
                    ),
                })
            }
            Self::UnknownMemberConstant(name) | Self::UnknownMemberConstantAt { name, .. } => {
                Some(format!("Unknown constant `{}`", name.to_display_string()))
            }
            _ => None,
        }
    }
}

impl std::fmt::Display for SourceInferenceError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::NameScope(error) => write!(f, "{error}"),
            Self::LevelSyntax(reason) => write!(f, "{reason}"),
            Self::Recursion(reason) => write!(f, "{reason}"),
            Self::Match(reason) => write!(f, "{reason}"),
            Self::Inductive(error) => write!(f, "{error}"),
            Self::Auxiliary(error) => write!(f, "{error}"),
            Self::Deriving(error) => write!(f, "{error}"),
            Self::EvaluationPrinting(error) => write!(f, "{error}"),
            Self::Option(error) => write!(f, "{error}"),
            // The pin's two wordings for `lean.unknownIdentifier`, verbatim.
            Self::UnknownConstant(name) | Self::UnknownConstantAt { name, .. } => {
                write!(f, "Unknown identifier `{}`", name.to_display_string())
            }
            Self::PreresolvedReference { name, feature } => write!(
                f,
                "pre-resolved identifier `{}` requires {feature}",
                name.to_display_string()
            ),
            Self::UnknownMemberConstant(name) | Self::UnknownMemberConstantAt { name, .. } => {
                write!(f, "Unknown constant `{}`", name.to_display_string())
            }
            Self::AutoBoundDependsOnExplicit { auto, explicit } => write!(
                f,
                "invalid auto implicit argument `{}`, it depends on explicitly provided argument `{}`",
                auto.to_display_string(),
                explicit.to_display_string()
            ),
            // The pin's wording (`elabAppAux`), with each interpretation named as it
            // names it: a root declaration as `_root_.x`.
            Self::AmbiguousTerm {
                name,
                interpretations,
            } => {
                write!(
                    f,
                    "Ambiguous term `{}`; Possible interpretations:",
                    name.to_display_string()
                )?;
                for (index, interpretation) in interpretations.iter().enumerate() {
                    let separator = if index == 0 { " " } else { ", " };
                    write!(f, "{separator}`{}`", interpretation_name(interpretation))?;
                }
                Ok(())
            }
            Self::EmptyBraces(notation, structure) => {
                write!(f, "overloaded, errors \n  {notation}\n  \n  {structure}")
            }
            Self::AmbiguousEmptyBraces => f.write_str(
                "Ambiguous term `{}`; Possible interpretations: `∅` and the empty structure instance",
            ),
            Self::AmbiguousSyntax { alternatives } => {
                f.write_str("Ambiguous term; Possible syntax interpretations:")?;
                for (index, alternative) in alternatives.iter().enumerate() {
                    let separator = if index == 0 { " " } else { ", " };
                    write!(f, "{separator}{alternative}")?;
                }
                Ok(())
            }
            Self::SyntaxChoiceFailed { failures } => {
                f.write_str("overloaded syntax, errors:")?;
                for (index, (alternative, reason)) in failures.iter().enumerate() {
                    let separator = if index == 0 { " " } else { "; " };
                    write!(f, "{separator}interpretation {alternative}: {reason}")?;
                }
                Ok(())
            }
            Self::SyntaxChoiceUndetermined { alternative } => write!(
                f,
                "overloaded syntax: interpretation {alternative} can be neither established nor \
                 ruled out here, so none is chosen"
            ),
            Self::OverloadFailed { name, failures } => {
                write!(f, "overloaded `{}`, errors:", name.to_display_string())?;
                for (index, (candidate, reason)) in failures.iter().enumerate() {
                    let separator = if index == 0 { " " } else { "; " };
                    write!(
                        f,
                        "{separator}`{}`: {reason}",
                        interpretation_name(candidate)
                    )?;
                }
                Ok(())
            }
            Self::OverloadUndetermined { name, candidate } => write!(
                f,
                "overloaded `{}`: the interpretation `{}` can be neither established nor \
                 ruled out here, so none is chosen",
                name.to_display_string(),
                interpretation_name(candidate)
            ),
            Self::InvalidNamedArgument(name) => write!(
                f,
                "invalid argument name `{}` for this application",
                name.to_display_string()
            ),
            Self::DuplicateNamedArgument(name) => {
                write!(f, "duplicate named argument `{}`", name.to_display_string())
            }
            Self::InvalidFieldReceiver(refusal) => {
                let function = match refusal.function.node() {
                    ExprNode::Const { name, .. } => format!("`{}`", name.to_display_string()),
                    _ => "the selected function".to_string(),
                };
                write!(
                    f,
                    "Invalid field notation: Function {function} does not have a usable \
                     parameter of type `{}` for which to substitute the receiver",
                    refusal.base.to_display_string()
                )
            }
            Self::InvalidFieldType(refusal) => {
                if let Some(message) = &refusal.lean_message {
                    f.write_str(message)
                } else if let Some((field, full_name)) = &refusal.absent {
                    write!(
                        f,
                        "Invalid field `{}`: The environment does not contain `{}`",
                        field.to_display_string(),
                        full_name.to_display_string()
                    )
                } else {
                    f.write_str(
                        "Invalid field notation: Field projection operates on types of the form \
                         `C ...` where C is a constant.",
                    )
                }
            }
            Self::DanglingDot(_) => {
                f.write_str("Invalid field notation: Identifier or numeral expected")
            }
            Self::UnusableFieldParameter(name) => write!(
                f,
                "field notation requires a usable parameter with type head `{}`",
                name.to_display_string()
            ),
            Self::ExpectedFunction | Self::FunctionCoercionAbsent => {
                write!(f, "source application requires a function type")
            }
            Self::Tactic(error) => write!(f, "{error}"),
            Self::ArithmeticInconclusive(reason) => {
                write!(f, "omega did not complete: {:?}", reason.cause)
            }
            Self::NativeEvaluation(error) => write!(f, "{error}"),
            Self::NativeEvaluationInconclusive(reason) => {
                write!(f, "native evaluation did not complete: {:?}", reason.cause)
            }
            Self::TacticMacro(error) => write!(f, "{error}"),
            Self::PatternMacroDiagnostic { declaration, message } => write!(
                f,
                "imported pattern macro {}: {message}",
                declaration.to_display_string()
            ),
            Self::OwnedMacroSuspension { problem, .. } => {
                write!(f, "imported macro awaits an enclosing argument: {problem}")
            }
            Self::Record(error) => write!(f, "{error}"),
            Self::TypeObligation(outcome) => {
                write!(f, "source type obligation failed: {outcome:?}")
            }
            // The checker's class and message, never its consumption: what conversion cost
            // is this engine's accounting, it moves with every kernel optimization, and the
            // typed verdict still carries it for any caller that needs it.
            Self::ConversionRefused(verdict) => match verdict.as_ref() {
                Verdict::Rejected { class, message, .. } => write!(
                    f,
                    "source conversion refused: {message} ({})",
                    class.as_str()
                ),
                Verdict::Accepted { .. } => write!(f, "source conversion refused: {verdict:?}"),
            },
            Self::RecordTerm(error) => write!(f, "{error}"),
            Self::ExpectedType => write!(f, "source annotation requires a type"),
            Self::UnresolvedHoles { count } => write!(
                f,
                "source elaboration left {count} unresolved metavariables"
            ),
            Self::UnresolvedUniverses => write!(f, "source elaboration left unresolved universes"),
            Self::InstanceSynthesisRequired(_) => write!(
                f,
                "native instance search could not resolve all instance arguments"
            ),
            Self::Eliminator(reason) => write!(f, "failed to elaborate eliminator, {reason}"),
            Self::UnsupportedRecursor(name) => write!(
                f,
                "code generator does not support recursor `{}` yet, consider using 'match ... with' and/or structural recursion",
                name.to_display_string()
            ),
            Self::UnsupportedFinLiteralPattern(reason) => {
                write!(f, "Fin literal pattern lowering is not supported: {reason}")
            }
            Self::UnsupportedRecordConstructor(reason) => {
                write!(f, "unsupported structure constructor: {reason}")
            }
            Self::AuxiliaryNotCompiled(name) => write!(
                f,
                "Failed to find LCNF signature for {}",
                name.to_display_string()
            ),
            Self::NoncomputableDependency(name) => write!(
                f,
                "failed to compile definition, consider marking it as 'noncomputable' because it depends on '{}', which is 'noncomputable'",
                scope::SourceScope::private_to_user_name(name).to_display_string()
            ),
            Self::InvalidMainType { .. } => write!(
                f,
                "`main` function must have type `(List String →)? IO (UInt32 | Unit | PUnit)`"
            ),
            Self::NoncomputableJournal(error) => write!(f, "{error}"),
            Self::ExternJournal(error) => write!(f, "{error}"),
            Self::ImplementedByJournal(error) => write!(f, "{error}"),
            Self::ComputedField(error) => write!(f, "{error}"),
            Self::MacroInlineJournal(error) => write!(f, "{error}"),
            Self::InvalidMacroInlineProvenance => {
                f.write_str("malformed native macro-inline recursor provenance")
            }
            Self::InvalidInstanceBinder => write!(
                f,
                "instance binder must end in a registered class with inferable parameters"
            ),
            Self::InstanceRegistry(error) => write!(f, "{error}"),
            Self::Symm(error) => write!(f, "{error}"),
            Self::Ext(error) => write!(f, "{error}"),
            Self::Congr(error) => write!(f, "{error}"),
            Self::CustomEliminator(error) => write!(f, "{error}"),
            Self::GrindPattern(error) => write!(f, "{error}"),
            Self::SimpSet(error) => write!(f, "{error}"),
            Self::ProtectedJournal(error) => write!(f, "{error}"),
            Self::DeprecationJournal(error) => write!(f, "{error}"),
            Self::DeprecatedArg(message) => write!(f, "{message}"),
            Self::AuxiliaryJournal(error) => write!(f, "{error}"),
            Self::EliminatorTags(error) => write!(f, "{error}"),
            Self::ObservationComplete => {
                write!(f, "source observation completed without admission")
            }
            Self::ResourceLimit => write!(f, "source elaboration work limit reached"),
            Self::Scope => write!(
                f,
                "source elaboration encountered an invalid expression scope"
            ),
            Self::Universe(error) => write!(f, "{error}"),
            Self::Unification(error) => write!(f, "{error}"),
            Self::AnonymousCtor(error) => write!(f, "{error}"),
            Self::Subst(error) => write!(f, "{error}"),
            Self::DottedIdent(error) => write!(f, "{error}"),
            // The pin's words.
            Self::CdotOutsideParentheses => f.write_str(
                "invalid occurrence of `·` notation, it must be surrounded by parentheses (e.g. `(· + 1)`)",
            ),
            Self::DoExpectedTypeNotMonad => f.write_str(
                "invalid `do` notation, expected type is not a monad application",
            ),
            Self::TypeMismatch { actual, expected } => write!(
                f,
                "Type mismatch: a term of type `{actual}` is expected to have type `{expected}`"
            ),
            Self::MutualHeader(error) => write!(f, "{error}"),
            Self::EquationTheorem(refusal) => write!(f, "{refusal}"),
        }
    }
}

impl std::error::Error for SourceInferenceError {}

#[derive(Clone)]
struct Typed {
    value: Expr,
    type_: Expr,
}

enum TermResult {
    Term(Typed),
    Tactic(tactics::imported_macros::TacticCompletion),
}

impl TermResult {
    fn term(self) -> Result<Typed, NatDefinitionElabError> {
        match self {
            Self::Term(term) => Ok(term),
            Self::Tactic(_) => Err(failure(SourceInferenceError::Scope)),
        }
    }
}

#[derive(Clone, Copy)]
enum ImplicitInsertion<'a> {
    ExplicitArgument,
    ApplicationEnd,
    InstanceQuery,
    Expected(Option<&'a Expr>),
    FieldReceiver,
}

/// Source typing constraints survive in the eventual declaration. Selection
/// constraints are different: an instance or rewrite occurrence may be chosen
/// only after equality has actually been established, even for ground terms.
#[derive(Clone, Copy, PartialEq, Eq)]
enum EquationPolicy {
    FinalAdmission,
    BeforeSelection,
    /// A `rw` occurrence query: the pin's `kabstract` runs `isDefEq` under `Rewrite.Config`,
    /// reducible transparency with offset constraints (vendored Init/Meta/Defs.lean:1732-1734,
    /// Lean/Meta/Tactic/Rewrite.lean:47).
    RewriteSelection,
    AfterSelection,
    DefaultInstance,
}

impl EquationPolicy {
    fn selects(self) -> bool {
        matches!(self, Self::BeforeSelection | Self::RewriteSelection)
    }
}

#[derive(Clone)]
struct SourceEquation {
    sides: (Expr, Expr),
    policy: EquationPolicy,
    /// A flush left this equation between two sorts over. Nothing but its universes decides it,
    /// so there is no use in another attempt before one of them is assigned.
    waits: bool,
}

/// What a non-final flush saw when it last stopped without progress. The
/// solver is deterministic, so a later flush over the same equations, under the
/// same metavariable and universe assignments and in the same local context,
/// defers in exactly the same way; replaying it only spends heartbeats. The
/// assignments are compared, not counted, since one can be replaced in place.
/// Rollback restores this with the rest of the context.
#[derive(Clone)]
struct StalledFlush {
    mvar_assignments: crate::shared_table::SharedTable<MVarId, crate::mvar::MetavarAssignment>,
    universe_assignments: crate::shared_table::SharedTable<LMVarId, Level>,
    lctx: crate::lctx::LocalContext,
    equations: Vec<((Expr, Expr), EquationPolicy)>,
}

impl SourceEquation {
    fn inference(left: Expr, right: Expr) -> Self {
        Self {
            sides: (left, right),
            policy: EquationPolicy::FinalAdmission,
            waits: false,
        }
    }
    fn selection(left: Expr, right: Expr) -> Self {
        Self {
            sides: (left, right),
            policy: EquationPolicy::BeforeSelection,
            waits: false,
        }
    }
    fn rewrite_selection(left: Expr, right: Expr) -> Self {
        Self {
            sides: (left, right),
            policy: EquationPolicy::RewriteSelection,
            waits: false,
        }
    }
    fn instance_result(left: Expr, right: Expr) -> Self {
        Self {
            sides: (left, right),
            policy: EquationPolicy::AfterSelection,
            waits: false,
        }
    }
    fn default_instance(left: Expr, right: Expr) -> Self {
        Self {
            sides: (left, right),
            policy: EquationPolicy::DefaultInstance,
            waits: false,
        }
    }
}

#[derive(Clone)]
enum GuardedBindingDecision {
    Pending(BytePos),
    Recovered(Box<NatDefinitionElabError>),
}

#[derive(Clone)]
struct GuardedInstanceRecovery {
    target: Option<MVarId>,
    in_body: bool,
}

#[derive(Clone, Default)]
pub(in crate::source) struct MatcherState {
    pub(in crate::source) matchers: Vec<matcher::Matcher>,
    compiled_value: Option<Expr>,
    sunfold_matcher: Option<(Expr, matcher::journal::Row)>,
    compiled_sunfold: Option<DefinitionVal>,
}

#[derive(Clone, Default)]
struct MatrixOwnership {
    next_id: u64,
    column_owner: std::collections::HashMap<Name, u64>,
    input_columns: std::collections::HashSet<Name>,
    specialized_evidence: std::collections::HashMap<u64, std::collections::HashSet<FVarId>>,
}

/// A declaration binder whose type failed only because an auto-bound local
/// head (such as `m` in `(x : m (Except ε α))`) still had an unassigned
/// metavariable type before later binders or the return type constrained it.
/// Resumed inside `with_auto_bound_implicits` once the header completes.
#[derive(Clone)]
struct PostponedBinderType {
    hole: Expr,
    syntax: Syntax,
    lctx: LocalContext,
    options: KVMap,
    source_scope: SourceScope,
    blocker: MVarId,
    problem: NatDefinitionElabError,
}

/// A `by ...` tactic block postponed while elaborating `simpa using ...`
/// (`Lean/Elab/Tactic/Simpa.lean:97`, `mayPostpone := true`) or when its
/// expected type still contains open expression metavariables (`elabByTactic`,
/// `Lean/Elab/Term.lean`), resumed once surrounding constraints fill those holes.
/// Represented with a closed telescope over `introduced` so enclosing binders
/// can close cleanly before resumption without escaping free variables.
#[derive(Clone)]
struct PostponedTactic {
    id: MVarId,
    target: Expr,
    lctx: LocalContext,
    introduced: Vec<LocalDecl>,
    options: KVMap,
    syntax: Syntax,
    tactic_macro_terms: usize,
}

/// A ground, local-instance-free `SynthInstance` answer cached across calls
/// within the same elaboration `Context` (mirroring Lean 4's
/// `Meta.Cache.synthInstance : ExprMap (Option Expr)`).
#[derive(Clone)]
struct CachedSynthAnswer {
    /// `Some((value, actual))` for a solved ground query; `None` for a failed
    /// ground query with no erased `outParam`s (`key == expected`).
    answer: Option<(Expr, Expr)>,
    /// Non-let ambient free variables referenced transitively by the cached
    /// query (and answer, when solved) together with their exact types.
    fvar_types: Vec<(FVarId, Expr)>,
}

type SynthCacheSnapshot = (
    Environment,
    crate::instances::scoped::ActiveScopes,
    KVMap,
    u64,
    Option<UnificationTransparency>,
    u64,
    u64,
);

#[derive(Clone, Default)]
struct SynthInstanceCache {
    snapshot: Option<SynthCacheSnapshot>,
    entries: std::collections::HashMap<Expr, Vec<CachedSynthAnswer>>,
    count: usize,
}

#[derive(Clone)]
struct Context {
    seldom: OnWrite<Seldom>,
    goal_tags: std::collections::HashMap<MVarId, Name>,
    trace_local_function_replay: bool,
    private_definition_body: bool,
    /// A frozen public instance header does not itself imply a private body:
    /// an explicitly exposed proof is checked in the public predecessor.
    private_instance_body: bool,
    // Completion may observe only a resolved declaration header. The value is
    // returned at that boundary; no body or declaration is constructed.
    declaration_header_probe: Option<bool>,
    /// Asks for the statement of a theorem instead of its proof ([`theorem_statement`]).
    statement_probe: Option<Option<ConstantVal>>,
    source_scope: OnWrite<SourceScope>,
    // Speculative tactics must observe rigid typing failures before choosing
    // their successful alternative. Outside speculation, ordinary final K1
    // admission retains its existing error boundary.
    attempt_depth: usize,
    // Custom simp dischargers reenter the ordinary proof driver. Keep their
    // host evaluator nesting bounded independently of the tactic worklist.
    simp_discharge_depth: usize,
    // Host-owned generated trees nest only while their evaluator is alive.
    tactic_macro_depth: usize,
    // Owned imported autoParam tactic trees may enter nested term evaluators.
    // Keep this host nesting bounded independently of each proof worklist.
    auto_param_depth: usize,
    // Per-snapshot cache of the checked runtime implementation view and its
    // extern/implemented_by journals for closed autoParam quotation decoding.
    auto_param_runtime_cache: Option<std::sync::Arc<optional::AutoParamRuntimeCache>>,
    // Term macro dispatch is active inside by proofs, including native tactics.
    tactic_macro_terms: usize,
    // Rejection-model checks observe actual macro expansions without executing
    // providers ahead of the ordinary term worklist or retaining borrowed trees.
    application_syntax: pattern_typing::ApplicationSyntax,
    txn: ElabTxn,
    kernel: Budget,
    next: u64,
    equations: Vec<SourceEquation>,
    stalled_flush: Option<StalledFlush>,
    instance_goals: Vec<MVarId>,
    /// Natural metavariables belonging to a `simp` rule's `[..]` parameters that
    /// unification may synthesize via `synthPending` when a class projection is
    /// stuck on them (`Lean/Meta/SynthInstance.lean:949-959`), without making
    /// them `SyntheticOpaque` or forcing synthesis before matching.
    pending_synth_holes: std::collections::HashSet<MVarId>,
    instance_origins: std::collections::HashMap<MVarId, instances::InstanceGoalOrigin>,
    // Generated untyped binders can acquire a class type only after their
    // introduction, without becoming local instances. Ordinary typed locals
    // remain eligible; deriving marks just those late-inferred arguments.
    excluded_local_instances: std::collections::HashSet<FVarId>,
    // Inference/instance goals closed over before they were solved (`instances.rs`).
    bound_metavars: Vec<instances::BoundMetavar>,
    // Nesting of pending instance synthesis started by unification, the pin's
    // `synthPendingDepth`. Bounded by `maxSynthPendingDepth`.
    synth_pending_depth: u64,
    // Nesting of overload trials (`overload.rs`). Bounded by `MAX_OVERLOAD_DEPTH`.
    overload_depth: u8,
    explicit_levels: usize,
    infer_level_params: bool,
    // Active `where finally` refinement frame depth whose synthetic holes (`?_`/`?x`)
    // are discharged right after `definition_body` returns, before final declaration closure.
    where_finally_refinement_depth: Option<usize>,
    // The instance registry, re-read only when it can have changed: every
    // numeric literal, operator and coercion asks it.
    registry_cache: crate::instances::RegistryCache,
    // Bounded cross-call cache of ground, local-instance-free `SynthInstance`
    // answers (mirroring Lean 4's `Meta.Cache.synthInstance`). Copy-on-write
    // via `Arc::make_mut` so speculative `Context::clone()` is O(1) and
    // rollback / control-vs-limited budget runs stay completely isolated.
    synth_instance_cache: std::sync::Arc<SynthInstanceCache>,
    // Open instance goals whose search would again find that an input is not known.
    waiting_goals: instances::waiting::WaitingGoals,
    // Imported `export` aliases, re-read only when the journal or the constants
    // change: every unresolved identifier consults them.
    alias_cache: crate::aliases::AliasCache,
    // Imported `protected` declarations, re-read on the same terms: an atomic
    // identifier never reaches one through a namespace or an alias.
    protected_cache: crate::protected_names::ProtectedCache,
    // Only explicitly generated/imported auxiliary declarations receive the
    // pin's eliminator elaboration; a declaration's suffix is insufficient.
    auxiliary_cache: crate::aux_recursors::AuxRecursorCache,
    // Explicit elab_as_elim tags do not grant auxiliary reduction or codegen behavior.
    eliminator_tag_cache: crate::eliminator_tags::ElabAsElimCache,
    // `@[deprecated]` declarations, re-read on the same terms as the protected set.
    deprecation_cache: crate::deprecations::DeprecationCache,
    // Per-tactic-call usage masks for `linter.unusedSimpArgs`. Restored with the
    // context on backtracking; flushed into `source_scope.simp_arg_lint` only on
    // completed elaboration.
    simp_arg_lints: Vec<scope::simp::lint::SimpCallLint>,
    // The pin's `Term.Context.checkDeprecated`: off in the header and body of a declaration that
    // is itself `@[deprecated]` (`withDeprecationContextFromAttrs`).
    check_deprecated: bool,
    // Registered simp rules' discrimination keys, shared by speculative snapshots.
    simp_key_cache: tactics::SimpKeyCache,
    // While simp chooses among its rules as the pin's traversal does, the post-order ordinal
    // of the earliest rewrite found so far: the next rule's occurrence search reads it once and
    // stops past it (`aclt.rs`, `simp_first_rewrite`).
    simp_reach_limit: Option<usize>,
    refinements: Vec<tactics::RefinementFrame>,
    // The declaration whose body is being elaborated (`definition_body`), so that field
    // notation naming it (`l.size` inside `T.size`) is recognized as a recursive reference
    // before the recursion context exists, as a direct `T.size l` already is.
    defining: Option<Name>,
    // Set only after a top-level well-founded lowering succeeds. The source
    // declaration result carries this status to post-admission metadata.
    well_founded_definition: bool,
    // Set once the definition's body refers to the definition itself, so it is
    // lowered as a recursion: the pin's `recExt` tag (`Lean/Meta/RecExt.lean`).
    recursive_definition: bool,
    // A supported compiler refusal suppressed by a noncomputable section.
    // Only the successful declaration result can carry it to post-admission metadata.
    noncomputable_definition: bool,
    // Whether the enclosing declaration itself carries an explicit `noncomputable` modifier
    // (`Lean/Elab/BuiltinTerm.lean:477`: `elabPrivateDecl` checks `isNoncomputable`, not
    // `[extern]`/`[macro_inline]`).
    declaration_is_noncomputable: bool,
    // Set while the `unfold` tactic expands a selection. The pin's `unfold` rewrites by the
    // unfold equation, so an occurrence whose match is stuck becomes a `match`, which a
    // compiled recursor application does not print as.
    unfold_tactic: bool,
    // Per-invocation simp settings, restored after nested simplifier and discharger calls.
    simp_unfold_partial_app: bool,
    // The simplifier's reduction policy also constrains its definitional matching.
    // Ordinary elaboration keeps its existing reduction settings outside this scope.
    simp_reductions: Option<reduce::SimpReductionConfig>,
    // Activated only by simplifier reduction queries, never by rule elaboration.
    simp_active_reductions: Option<reduce::SimpReductionConfig>,
    // The ambient transparency `with_reducible`, `with_reducible_and_instances` and
    // `with_unfolding_none` set for the tactics they run (`withReducible` &c., vendored
    // src/Lean/Elab/Tactic/BuiltinTactic.lean). `None` is the elaborator's own default.
    tactic_transparency: Option<UnificationTransparency>,
    // Field notation whose receiver type is awaiting a later constraint.
    postponed_fields: Vec<record_terms::PostponedField>,
    // Coercions whose value was still open (`mkCoe`'s `.undef`), resumed by
    // instance synthesis and refused, as they were found, on its final pass.
    postponed_coercions: Vec<coercions::PostponedCoercion>,
    // `h ▸ e` substitutions whose expected type still held metavariables.
    postponed_substs: Vec<subst::PostponedSubst>,
    forcing_postponed_tactic: bool,
    postpone_simpa_tactics: usize,
    postpone_simpa_lctx_len: Option<usize>,
    postponed_tactic_base_lctx: Option<usize>,
    in_auto_bound_header: bool,
    allow_binder_postpone: bool,
    binder_suspension: Option<MVarId>,
    // Set only after an unnamed WF conditional retained evidence while source
    // inference was incomplete. Its private marker is reconsidered after
    // ordinary metavariable instantiation; other declarations skip that walk.
    deferred_conditional_forms: bool,
    // Pure results for already-instantiated expressions. Immutable keys retain
    // their inputs, and speculative contexts share this bounded optimization.
    deferred_conditional_cache:
        std::sync::Arc<std::sync::Mutex<std::collections::HashMap<Expr, Expr>>>,
    // Argument queues borrow syntax from their term worklist. Nested overload
    // trials cannot own those queues, but must know that pending synthetic work
    // may still reveal a function type before establishing terminal failure.
    pending_source_arguments: bool,
    // `no_implicit_lambda% e` around a term a tactic elaborates (`term_without_implicit_lambda`):
    // read and cleared by the next term worklist, which visits its root term without it.
    block_root_implicit_lambda: bool,
    // Depth of default recursive `simp` premise discharging (`maxDischargeDepth = 2`).
    simp_premise_depth: usize,
    // Internal flag allowing `simp` root-matching to detect `noImplicitLambda`
    // annotation-stripping no-op rules (`ge_iff_le` / `gt_iff_lt`).
    simp_allow_root_noop: bool,
    // Hypothesis local currently being simplified (`simp_all` / `simp at h`):
    // excluded from `SimpRule::Local`, `simp_selected_proof`, and local premise
    // discharge so `PostRuleIndex` stays aligned without cloning `rules`.
    simp_excluded_local: Option<FVarId>,
    // Only entry points that return all ordered effects may create auxiliaries.
    allow_auxiliary_declarations: bool,
    // Only entry points that admit matchers (or scratch-admit example auxiliaries) may emit
    // declared matchers for inline `match` expressions.
    allow_inline_matchers: bool,
    // Inside `example`, inline matchers are scratch-only auxiliaries (pushed to
    // `auxiliary_declarations`) rather than persistent module matchers.
    inline_matcher_as_auxiliary: bool,
    // Pointer identity of a `def` body's root `Term.match` so `capture_equation_info` remains
    // its sole matcher/equation producer (preserving `compiled_value` and `equation_info`).
    root_def_match_syntax: Option<usize>,
    // A public owner's hidden body creates private auxiliaries even though the
    // owner's declaration scope still exports its frozen public signature.
    private_auxiliary_declarations: bool,
    aux_lemma_cache: tactics::AuxLemmaCache,
    private_proof_cache: tactics::auxiliary::PrivateProofCache,
    fun_ind_cache: tactics::FunIndCache,
    /// Reducing a matcher's discriminants below default transparency: `canUnfoldAtMatcher`'s
    /// definitions unfold too (`reduce::matcher`).
    matcher_unfold: bool,
    /// Active when `simp +singlePass` is set: replacement subtrees produced by
    /// earlier rule applications in the same `simp` call are frozen so neither
    /// they nor their subterms are re-simplified in the same pass.
    simp_single_pass: bool,
    /// Active when `simp +contextual` is set: propositional antecedents of
    /// implications are added as local simp rules when simplifying their body.
    simp_contextual: bool,
    /// Active when `simp` has `dsimp := true` (default): definitional
    /// simplification (including `rfl` lemmas on fixed/dependent arguments).
    simp_dsimp: bool,
    /// Only the definition body's root match is watched. Its borrowed syntax
    /// stays alive through equation capture, and the watch is cleared before
    /// definition elaboration returns. No owned macro allocation is registered.
    equation_pattern_source: Option<usize>,
    equation_macro_work: Option<std::sync::Arc<equation_theorems::macro_replay::Work>>,
}

/// The state of a [`Context`] that few steps change. Speculation copies contexts all the time, and
/// the copies share this until one of them changes any of it.
#[derive(Clone)]
struct Seldom {
    inspection: Option<inspect::Probe>,
    references: Option<inspect::ReferenceCollector>,
    traces: trace::TraceLog,
    // Information messages (`trace::Context::log_info`): elaboration state, restored with it.
    infos: Vec<trace::SourceTrace>,
    // Conversion goals `lhs = ?rhs`, which the pin annotates as `lhs` (`mkLHSGoalRaw`, vendored
    // Lean/Elab/Tactic/Conv/Basic.lean) and a goal display shows as `| lhs`.
    conv_goals: std::collections::HashSet<MVarId>,
    // Rewritten hypotheses: the pin asserts each and applies the new goal to its proof, which
    // `instantiateMVars` beta-reduces away when nothing reads it, so such a binding nothing
    // reads leaves the term (and with it every use of the hypothesis it rewrote).
    discarded_lets: std::collections::HashSet<FVarId>,
    trace_local_names: std::collections::HashMap<FVarId, Name>,
    trace_auxiliary_locals: std::collections::HashSet<FVarId>,
    trace_pattern_inputs: std::collections::HashSet<Name>,
    trace_pattern_aliases: std::collections::HashSet<FVarId>,
    trace_pattern_cases: std::collections::HashMap<FVarId, trace::PatternCase>,
    trace_matched_columns: std::collections::HashMap<Name, std::collections::HashSet<Name>>,
    trace_hidden_columns: std::collections::HashSet<Name>,
    trace_body_binders: std::collections::HashSet<FVarId>,
    // The parameters of the declaration's header. The pin closes the header with
    // `mkForallFVars`, which head-beta-reduces each domain (`MkBinding.mkBinding`,
    // vendored `MetavarContext.lean:1169`), and opens it again for the body.
    header_parameters: std::collections::HashSet<FVarId>,
    // Declared Pi binder names for equation-column and opened-lambda locals whose
    // `lctx` names are inaccessible or renamed (`| 0 => ...`, `fun y => ...`).
    // Recursive self-references consult this table so named calls `(n := ...)`
    // match the declared header type without exposing those names as locals.
    declared_binder_names: std::collections::HashMap<FVarId, Name>,
    // Elimination fields no alternative named: the pin's inaccessible `n✝`, which
    // `rename_i`/`next`/`case` may name. Other anonymous locals are this engine's own.
    unnamed_fields: std::collections::HashSet<FVarId>,
    // Synthetic `let x := ctor fields` locals created by source `match` branches to keep
    // the original discriminant visible; if a later tactic elimination reverts one past
    // its newly-introduced fields/IHs, `reverted_match_discriminants` anchors it back
    // before the elimination's first field for `rename_i` ordering parity with the pin.
    match_reintroduced_discriminants: std::collections::HashSet<FVarId>,
    reverted_match_discriminants: std::collections::HashMap<FVarId, FVarId>,
    // Public proof declarations fix their signatures in the exported world
    // before their bodies may see private imports. Both environments remain
    // untrusted elaborator inputs; complete bodies require ordinary admission.
    private_proof_body: Option<(Environment, std::sync::Arc<SourceScope>)>,
    // Separate private module world retained for `private_decl%` inside exposed
    // public declarations (`Lean/Elab/BuiltinTerm.lean:465-482`).
    private_decl_world: Option<(Environment, std::sync::Arc<SourceScope>)>,
    // An exported data header may deny accidental auto-binding of an existing
    // private name without enabling private lookup or `private_decl%` bodies.
    auto_bound_private_names: Option<Environment>,
    // A public deriving command resolves and checks in the exported world,
    // while fresh generated names must also avoid its private predecessor.
    // This snapshot is consulted only by name generation.
    generated_name_environment: Option<Environment>,
    public_theorem_signature: Option<ConstantVal>,
    public_definition_header: Option<public_body::Header>,
    public_instance_signature: Option<instance_command::PublicHeader>,
    /// The pin's `getDeclName?`, independent of recursion's temporary owner.
    diagnostic_declaration: Option<Name>,
    guarded_binding_decision: Option<GuardedBindingDecision>,
    guarded_instance: Option<GuardedInstanceRecovery>,
    // Opaque assertions remain parameter assumptions until their continuations
    // have been checked. Visibility comes from lctx, including after rollback.
    opaque_locals: std::collections::HashSet<FVarId>,
    // Generated pattern discriminants and shared record sources stay in
    // scope for elaboration but are invisible to tactics and goal display.
    hidden_generated_locals: std::collections::HashSet<Name>,
    // Unlike ordinary `have` values, local recursive definitions remain
    // opaque after leaving their lexical scope, until their enclosing
    // declaration has completed all source constraints.
    deferred_local_functions: Vec<local_functions::Deferred>,
    local_function_lifting: local_functions::lifting::Lifting,
    header_hygiene: Option<Box<header_hygiene::HeaderHygiene>>,
    level_params: Vec<Name>,
    // Stable private names link raw IHs to checked specializations. Actual
    // declarations in the local context decide visibility, including rollback.
    induction_specializations: Vec<(Name, Name)>,
    matrix_rows: std::collections::HashSet<Name>,
    // Generated pattern columns at a constructor's parameter positions. The pin
    // makes those positions inaccessible, so a match binds nothing there, and a
    // source name the pattern matrix aliased to such a column is refused.
    inaccessible_columns: std::collections::HashSet<Name>,
    // Only compiler-generated aliases may expose their already checked referent.
    matrix_aliases: std::collections::HashMap<FVarId, Expr>,
    // Synthetic let bindings produced by record-pattern projection destructuring
    // (`have ⟨a, b⟩ := h`); in Lean 4 these are plain non-let `cdecl` hypotheses.
    pattern_projection_locals: std::collections::HashSet<FVarId>,
    pattern_equality_aliases: std::collections::HashSet<FVarId>,
    // Private matrix receivers whose constructor is needed to prove x@h:p.
    matrix_equality_columns: std::collections::HashSet<Name>,
    // Distinct symbolic columns can select one constructor field. Only the typed matcher
    // creates these aliases, and both names are unspellable generated column identities.
    matrix_field_aliases: std::collections::HashMap<Name, Name>,
    // Record labels select checked projections from physical constructor columns.
    matrix_record_projections: std::collections::HashMap<Name, Vec<(Name, Vec<Name>)>>,
    // Constructor columns shared by named/positional layouts, including their descendants.
    matrix_shared_columns: std::collections::HashSet<Name>,
    // Local instances of generated columns specialized to a constructor result
    // index by a checked outer elimination. Key by binder identity: a sibling
    // branch can use the same private column name at a different index.
    matrix_refined_indices: std::collections::HashSet<FVarId>,
    // Lazily allocated pattern-matrix ownership and root input-column metadata.
    // Boxed so `Context` stays small on 128 KiB debug test stacks.
    matrix_ownership: Option<Box<MatrixOwnership>>,
    // A written match the pattern-matrix compiler lowered, by its last input's binder: the
    // inputs in order and the alternatives' patterns, typed as the pin types them once that
    // binder is in scope (`pattern_typing`).
    pattern_typing_checks: std::collections::HashMap<Name, (Vec<Name>, Vec<Syntax>)>,
    // Each resolution of a deprecated constant, in elaboration order (`deprecated.rs`). Rollback
    // restores it with the rest of the context, as the pin's `SavedState.restore` restores the
    // message log; a completed elaboration publishes it.
    deprecated_uses: Vec<crate::deprecations::DeprecatedUse>,
    // The declaration(s) being elaborated that are `protected`, held back from
    // atomic self-references just as the pin's `applyVisibility` holds them back.
    protected_declarations: Vec<Name>,
    /// Synthetic-hole user names belong to the declaration's metavariable
    /// context, not to one refine call (pin BuiltinTerm.lean:81).
    named_refinement_holes: std::collections::HashMap<Name, tactics::ProofGoal>,
    // The initial ordinary body sees the declaration's typed auxiliary local,
    // before surviving self references select structural/WF compilation.
    predefinition: Option<recursion::Predefinition>,
    // Saved metavariable local contexts may outlive the initial auxiliary
    // binding. Retired self locals remain hidden from implicit proof search.
    private_self_ids: std::collections::HashSet<FVarId>,
    // Omitted result types of the recursive definitions being elaborated, innermost last
    // (`recursion::omitted_result_type`): each body is checked against its `body` hole in the
    // parameters' context, while its recursive reference uses `reference`, `?F x₁ … xₙ`.
    omitted_results: Vec<recursion::OmittedResult>,
    recursion: Option<recursion::Recursion>,
    well_founded: Option<recursion::WellFounded>,
    // Set while one member of a mutual well-founded group is elaborated against
    // the group's shared fixpoint (`recursion::well_founded::mutual`).
    mutual_member: Option<recursion::MutualMember>,
    /// One member of a shared-family structural SCC, using a checked below dictionary.
    mutual_structural_member: Option<recursion::StructuralMember>,
    // A successful singleton well-founded lowering's executable body. It is
    // closed and checked separately from the safe logical fixpoint.
    well_founded_executable: Option<recursion::WellFoundedExecutable>,
    // Definitions whose structural lowering succeeded through the `brecOn` dictionary
    // (`recursion/course.rs`). Each is compiled from its original body, as the pin compiles
    // a structural pre-definition (`recursion::structural_companion`).
    course_definitions: Vec<Name>,
    // Enabled only by the batch-only partial-definition entry point. A recursive
    // body needs its opaque logical interface AND its executable companion.
    partial: Option<partial::State>,
    // A local recursive helper suspends its parent's structural compiler.
    // Complete parent calls still lower against that parent's hypotheses
    // before the helper closes over them as an opaque value.
    enclosing_recursions: Vec<recursion::Recursion>,
    // Eliminator applications waiting for their expected type (`elabAsElim`'s
    // postponement), resumed after default instances run.
    postponed_eliminators: Vec<eliminator::PostponedEliminator>,
    // `by ...` tactic blocks postponed during `simpa using ...` or when their
    // expected type still holds open expression metavariables.
    postponed_tactics: Vec<PostponedTactic>,
    // Declaration binder types awaiting a later constraint on an auto-bound
    // head's type (e.g. `(x : m (Except ε α)) : ... ExceptT ε m α`).
    postponed_binder_types: Vec<PostponedBinderType>,
    auto_bound_own_names: Vec<Name>,
    header_deferred_error: Option<NatDefinitionElabError>,
    header_deferred_holes: Vec<MVarId>,
    // Resumed argument failures are delayed source diagnostics, just like the
    // pin's synthetic metavariable errors. Tactic/recursion rollback restores
    // them; a selected declaration can never discard them or admit its holes.
    postponed_application_errors: Vec<NatDefinitionElabError>,
    // The expected types of the `no_implicit_lambda%` terms being elaborated. The pin's
    // annotation stays on that type (`mkNoImplicitLambdaAnnotation`, vendored
    // `Lean/Elab/BuiltinTerm.lean:208-209`), so every term elaborated against it, and every goal
    // made with it, goes without the implicit lambda.
    no_implicit_lambda_types: Vec<Expr>,
    // Expected type hint for the leading `_` hole of a `calc` continuation step
    // (`annotateFirstHoleWithType`, `Lean/Elab/Calc.lean:63-74`), keyed by the
    // exact syntax node address so sibling `_` holes are unaffected.
    calc_leading_hole: Option<(usize, Expr)>,
    // Recursors the source names directly, which a compiled declaration may not apply
    // (`codegen.rs`). Rollback restores them with the rest of the context.
    source_recursors: Vec<Name>,
    // The embedding engine's native evaluator (`crate::native`). Only an entry point that
    // carries `auxiliary_declarations` on to admission sets it; elsewhere
    // `native_decide` refuses typed.
    native: Option<crate::native::NativeProvider>,
    // Ordered declarations added by successful proof elaboration. These are
    // candidates for independent engine admission, never publication receipts.
    auxiliary_declarations: Vec<Declaration>,
    auxiliary_visibility: AuxiliaryVisibility,
    // The pin's `DeclNameGenerator` for the declaration being elaborated (`mkAuxDeclName`).
    aux_names: Option<tactics::AuxNames>,
    // Header quotations share their own generator before the body starts its
    // declaration scope (and, for a theorem, its asynchronous child scope).
    header_aux_names: Option<tactics::AuxNames>,
    /// The definition's root `match`, read for its equation theorems
    /// (`equation_theorems::capture`), once the definition is elaborated.
    equation_info: Option<equation_theorems::journal::Record>,
    /// Boxed so `Context` stays compact on small host stacks.
    matcher_state: Option<Box<MatcherState>>,
    /// Enclosing binder types (outermost to innermost) while reducing beneath
    /// un-opened binders in `simp_unfold_selected` / `source_eta_types_equal`,
    /// so `source_structure_eta_iota` can typecheck loose `BVar` majors.
    source_bvar_types: Vec<Expr>,
    simp_single_pass_frozen: Vec<Expr>,
    equation_patterns: Option<std::sync::Arc<Vec<Syntax>>>,
    equation_macros: Option<equation_theorems::macro_replay::Rows>,
}

impl std::ops::Deref for Context {
    type Target = Seldom;

    fn deref(&self) -> &Seldom {
        &self.seldom
    }
}

impl std::ops::DerefMut for Context {
    fn deref_mut(&mut self) -> &mut Seldom {
        &mut self.seldom
    }
}

fn has_holes(expression: &Expr) -> bool {
    expression.has_expr_mvar() || expression.has_level_mvar()
}

fn failure(reason: SourceInferenceError) -> NatDefinitionElabError {
    NatDefinitionElabError::Inference(reason)
}

/// Both sides are sorts.
fn relates_sorts(sides: &(Expr, Expr)) -> bool {
    let is_sort = |mut term: &Expr| {
        while let ExprNode::MData { expr, .. } = term.node() {
            term = expr;
        }
        matches!(term.node(), ExprNode::Sort { .. })
    };
    is_sort(&sides.0) && is_sort(&sides.1)
}

/// The refusals after which a source batch gets its one safe-definition retry.
fn retries_with_delta(result: &Result<UnificationReport, UnificationError>) -> bool {
    matches!(
        result,
        Err(UnificationError::Deferred(
            UnificationDeferred::UnsupportedEquation | UnificationDeferred::NotAPattern
        )) | Err(UnificationError::Metavariable(
            MetavarError::OccursCheckFailed { .. }
        ))
    )
}

impl Context {
    fn new(env: &Environment, kernel: Budget) -> Self {
        let mut txn = ElabTxn::new(env.clone(), KVMap::new(), 0);
        txn.budget.max_heartbeats = crate::txn::ElabBudget::command_heartbeats(&txn.options);
        let registry_cache = txn.registry_cache.clone();
        let seldom = Seldom {
            inspection: None,
            references: None,
            traces: trace::TraceLog::default(),
            infos: Vec::new(),
            conv_goals: std::collections::HashSet::new(),
            discarded_lets: std::collections::HashSet::new(),
            trace_local_names: std::collections::HashMap::new(),
            trace_auxiliary_locals: std::collections::HashSet::new(),
            trace_pattern_inputs: std::collections::HashSet::new(),
            trace_pattern_aliases: std::collections::HashSet::new(),
            trace_pattern_cases: std::collections::HashMap::new(),
            trace_matched_columns: std::collections::HashMap::new(),
            trace_hidden_columns: std::collections::HashSet::new(),
            trace_body_binders: std::collections::HashSet::new(),
            header_parameters: std::collections::HashSet::new(),
            declared_binder_names: std::collections::HashMap::new(),
            unnamed_fields: std::collections::HashSet::new(),
            match_reintroduced_discriminants: std::collections::HashSet::new(),
            reverted_match_discriminants: std::collections::HashMap::new(),
            private_proof_body: None,
            private_decl_world: None,
            auto_bound_private_names: None,
            generated_name_environment: None,
            public_theorem_signature: None,
            public_definition_header: None,
            public_instance_signature: None,
            diagnostic_declaration: None,
            guarded_binding_decision: None,
            guarded_instance: None,
            opaque_locals: std::collections::HashSet::new(),
            hidden_generated_locals: std::collections::HashSet::new(),
            deferred_local_functions: Vec::new(),
            local_function_lifting: local_functions::lifting::Lifting::default(),
            header_hygiene: None,
            level_params: Vec::new(),
            induction_specializations: Vec::new(),
            matrix_rows: std::collections::HashSet::new(),
            inaccessible_columns: std::collections::HashSet::new(),
            matrix_aliases: std::collections::HashMap::new(),
            pattern_projection_locals: std::collections::HashSet::new(),
            pattern_equality_aliases: std::collections::HashSet::new(),
            matrix_equality_columns: std::collections::HashSet::new(),
            matrix_field_aliases: std::collections::HashMap::new(),
            matrix_record_projections: std::collections::HashMap::new(),
            matrix_shared_columns: std::collections::HashSet::new(),
            matrix_refined_indices: std::collections::HashSet::new(),
            matrix_ownership: None,
            pattern_typing_checks: std::collections::HashMap::new(),
            deprecated_uses: Vec::new(),
            protected_declarations: Vec::new(),
            named_refinement_holes: std::collections::HashMap::new(),
            predefinition: None,
            private_self_ids: std::collections::HashSet::new(),
            omitted_results: Vec::new(),
            recursion: None,
            well_founded: None,
            mutual_member: None,
            mutual_structural_member: None,
            well_founded_executable: None,
            course_definitions: Vec::new(),
            partial: None,
            enclosing_recursions: Vec::new(),
            postponed_eliminators: Vec::new(),
            postponed_tactics: Vec::new(),
            postponed_binder_types: Vec::new(),
            auto_bound_own_names: Vec::new(),
            header_deferred_error: None,
            header_deferred_holes: Vec::new(),
            postponed_application_errors: Vec::new(),
            no_implicit_lambda_types: Vec::new(),
            calc_leading_hole: None,
            source_recursors: Vec::new(),
            native: None,
            auxiliary_declarations: Vec::new(),
            auxiliary_visibility: AuxiliaryVisibility::default(),
            aux_names: None,
            header_aux_names: None,
            equation_info: None,
            matcher_state: None,
            source_bvar_types: Vec::new(),
            simp_single_pass_frozen: Vec::new(),
            equation_patterns: None,
            equation_macros: None,
        };
        Self {
            seldom: OnWrite::new(seldom),
            goal_tags: std::collections::HashMap::new(),
            trace_local_function_replay: false,
            private_definition_body: false,
            private_instance_body: false,
            declaration_header_probe: None,
            statement_probe: None,
            source_scope: OnWrite::default(),
            attempt_depth: 0,
            simp_discharge_depth: 0,
            tactic_macro_depth: 0,
            auto_param_depth: 0,
            auto_param_runtime_cache: None,
            tactic_macro_terms: 0,
            application_syntax: pattern_typing::ApplicationSyntax::default(),
            txn,
            kernel,
            next: 0,
            equations: Vec::new(),
            stalled_flush: None,
            instance_goals: Vec::new(),
            pending_synth_holes: std::collections::HashSet::new(),
            instance_origins: std::collections::HashMap::new(),
            excluded_local_instances: Default::default(),
            bound_metavars: Vec::new(),
            synth_pending_depth: 0,
            overload_depth: 0,
            explicit_levels: 0,
            infer_level_params: false,
            where_finally_refinement_depth: None,
            registry_cache,
            synth_instance_cache: std::sync::Arc::new(SynthInstanceCache::default()),
            waiting_goals: instances::waiting::WaitingGoals::default(),
            alias_cache: crate::aliases::AliasCache::default(),
            protected_cache: crate::protected_names::ProtectedCache::default(),
            auxiliary_cache: crate::aux_recursors::AuxRecursorCache::default(),
            eliminator_tag_cache: crate::eliminator_tags::ElabAsElimCache::default(),
            deprecation_cache: crate::deprecations::DeprecationCache::default(),
            simp_arg_lints: Vec::new(),
            check_deprecated: true,
            simp_key_cache: tactics::SimpKeyCache::of_this_thread(),
            simp_reach_limit: None,
            refinements: Vec::new(),
            defining: None,
            well_founded_definition: false,
            recursive_definition: false,
            noncomputable_definition: false,
            declaration_is_noncomputable: false,
            unfold_tactic: false,
            simp_unfold_partial_app: false,
            simp_reductions: None,
            simp_active_reductions: None,
            tactic_transparency: None,
            postponed_fields: Vec::new(),
            postponed_coercions: Vec::new(),
            postponed_substs: Vec::new(),
            forcing_postponed_tactic: false,
            postpone_simpa_tactics: 0,
            postpone_simpa_lctx_len: None,
            postponed_tactic_base_lctx: None,
            in_auto_bound_header: false,
            allow_binder_postpone: false,
            binder_suspension: None,
            deferred_conditional_forms: false,
            deferred_conditional_cache: Default::default(),
            pending_source_arguments: false,
            block_root_implicit_lambda: false,
            simp_premise_depth: 0,
            simp_allow_root_noop: false,
            simp_excluded_local: None,
            allow_auxiliary_declarations: false,
            allow_inline_matchers: false,
            inline_matcher_as_auxiliary: false,
            root_def_match_syntax: None,
            private_auxiliary_declarations: false,
            aux_lemma_cache: Default::default(),
            private_proof_cache: Default::default(),
            fun_ind_cache: Default::default(),
            matcher_unfold: false,
            simp_single_pass: false,
            simp_contextual: false,
            simp_dsimp: true,
            equation_pattern_source: None,
            equation_macro_work: None,
        }
    }

    /// Hand this completed elaboration's `simp` argument usage masks to the command's sink.
    pub(super) fn flush_simp_arg_lints(&self) {
        if let Some(sink) = &self.source_scope.simp_arg_lint {
            sink.record_all(&self.simp_arg_lints);
        }
    }

    pub(in crate::source) fn take_matcher_effects(
        &mut self,
    ) -> (
        Vec<matcher::Matcher>,
        Option<Expr>,
        Option<Box<DefinitionVal>>,
    ) {
        match self.matcher_state.take() {
            Some(state) => (
                state.matchers,
                state.compiled_value,
                state.compiled_sunfold.map(Box::new),
            ),
            None => (Vec::new(), None, None),
        }
    }

    fn tick(&mut self) -> Result<(), NatDefinitionElabError> {
        self.charge_equation_macro_work()?;
        self.txn
            .budget
            .check_heartbeat()
            .map_err(|_| failure(SourceInferenceError::ResourceLimit))
    }

    /// The same limit has one name, whether [`Self::tick`] or the unifier met it: a stop with no
    /// heartbeats left is one that the option maxHeartbeats decides about.
    fn named_stop(&self, problem: NatDefinitionElabError) -> NatDefinitionElabError {
        let budget = &self.txn.budget;
        let spent = budget.max_heartbeats > 0 && budget.heartbeats_consumed > budget.max_heartbeats;
        match problem {
            NatDefinitionElabError::Inference(SourceInferenceError::ResourceLimit) if spent => {
                failure(SourceInferenceError::Unification(Box::new(
                    UnificationError::HeartbeatLimit,
                )))
            }
            problem => problem,
        }
    }

    fn alloc_matrix_id(&mut self) -> Result<u64, NatDefinitionElabError> {
        let state = self.matrix_ownership.get_or_insert_with(Box::default);
        let id = state.next_id;
        state.next_id = state
            .next_id
            .checked_add(1)
            .ok_or_else(|| failure(SourceInferenceError::ResourceLimit))?;
        Ok(id)
    }

    fn record_matrix_column_owner(&mut self, name: Name, owner: u64, is_input: bool) {
        let state = self.matrix_ownership.get_or_insert_with(Box::default);
        state.column_owner.insert(name.clone(), owner);
        if is_input {
            state.input_columns.insert(name);
        }
    }

    fn matrix_column_owner_of(&self, name: &Name) -> Option<u64> {
        self.matrix_ownership
            .as_ref()
            .and_then(|state| state.column_owner.get(name).copied())
    }

    fn is_matrix_input_column(&self, name: &Name) -> bool {
        self.matrix_ownership
            .as_ref()
            .is_some_and(|state| state.input_columns.contains(name))
    }

    fn record_matrix_specialized_evidence(&mut self, owner: u64, id: FVarId) {
        let state = self.matrix_ownership.get_or_insert_with(Box::default);
        state
            .specialized_evidence
            .entry(owner)
            .or_default()
            .insert(id);
    }

    fn is_matrix_specialized_evidence(&self, owner: u64, id: &FVarId) -> bool {
        self.matrix_ownership.as_ref().is_some_and(|state| {
            state
                .specialized_evidence
                .get(&owner)
                .is_some_and(|ids| ids.contains(id))
        })
    }

    fn fresh_name(&mut self) -> Result<Name, NatDefinitionElabError> {
        self.tick()?;
        let id = self.next;
        self.next = self
            .next
            .checked_add(1)
            .ok_or_else(|| failure(SourceInferenceError::ResourceLimit))?;
        Ok(Name::num(Name::from_components(["_fln_source"]), id))
    }

    /// Hygienic binder. Macro scopes keep it out of source lookup (`h` does not
    /// see `h✝`) while `assumption` can still use the local. Anonymous or
    /// `_fln*` stems fall back to `a`, matching Lean's inaccessible-name printer.
    pub(super) fn fresh_inaccessible(
        &mut self,
        stem: &Name,
    ) -> Result<Name, NatDefinitionElabError> {
        self.tick()?;
        let id = self.next;
        self.next = self
            .next
            .checked_add(1)
            .ok_or_else(|| failure(SourceInferenceError::ResourceLimit))?;
        let erased = stem.erase_macro_scopes();
        let base = if erased.is_anonymous() || erased.to_display_string().starts_with("_fln") {
            Name::from_components(["a"])
        } else {
            erased
        };
        let hyg = base.append_core(&Name::from_components(["_@", "_internal", "_hyg"]));
        Ok(Name::num(hyg, id))
    }

    /// The binder of a `let` or `have`: `name`, or for `_` the `x✝` that `mkFreshIdent` makes
    /// (vendored `Lean/Elab/Binders.lean:900`).
    fn local_binder_name(&mut self, name: Option<Name>) -> Result<Name, NatDefinitionElabError> {
        match name {
            Some(name) => Ok(name),
            None => self.fresh_inaccessible(&Name::from_components(["x"])),
        }
    }

    fn level(&mut self) -> Result<Level, NatDefinitionElabError> {
        let id = LMVarId(self.fresh_name()?);
        self.txn.universes.register_fresh(id.clone());
        Ok(Level::mvar(id))
    }

    fn assign_level(&mut self, id: LMVarId, level: Level) -> Result<(), NatDefinitionElabError> {
        self.txn.universes.assign_scoped(id, level).map_err(|id| {
            failure(SourceInferenceError::Unification(Box::new(
                UnificationError::Deferred(UnificationDeferred::ReadOnlyUniverse(id)),
            )))
        })?;
        Ok(())
    }

    fn type_expected(&mut self) -> Result<Expr, NatDefinitionElabError> {
        Ok(Expr::sort(self.level()?))
    }

    fn hole(&mut self, type_: Expr) -> Result<Expr, NatDefinitionElabError> {
        let name = self.fresh_name()?;
        let id = MVarId(name.clone());
        self.txn.mvars.declare(
            id.clone(),
            name,
            type_,
            self.txn.lctx.clone(),
            MetavarKind::Natural,
            0,
            None,
        );
        Ok(Expr::mvar(id))
    }

    fn hole_named(&mut self, user_name: Name, type_: Expr) -> Result<Expr, NatDefinitionElabError> {
        if user_name.is_anonymous() {
            return self.hole(type_);
        }
        let name = self.fresh_name()?;
        let id = MVarId(name);
        self.txn.mvars.declare(
            id.clone(),
            user_name,
            type_,
            self.txn.lctx.clone(),
            MetavarKind::Natural,
            0,
            None,
        );
        Ok(Expr::mvar(id))
    }

    fn instantiate(&mut self, value: &Expr) -> Result<Expr, NatDefinitionElabError> {
        self.tick()?;
        if !self.bound_metavars.is_empty() {
            self.settle_bound_metavars()?;
        }
        let value = self
            .txn
            .instantiate_expr(value)
            .map_err(|error| failure(SourceInferenceError::Universe(error)))?;
        if self.deferred_conditional_forms {
            self.canonicalize_deferred_conditionals(&value)
        } else {
            Ok(value)
        }
    }

    fn substitute(&mut self, body: &Expr, argument: &Expr) -> Result<Expr, NatDefinitionElabError> {
        self.tick()?;
        body.subst_loose(0, std::slice::from_ref(argument))
            .map_err(|_| failure(SourceInferenceError::Scope))
    }

    /// Map `syntax`'s normalized command-local start byte back to its original
    /// command-relative byte offset (accounting for any CRLF inside the command
    /// when `source_site` is available).
    pub(super) fn syntax_original_offset(&self, syntax: &Syntax) -> Option<BytePos> {
        let (start, _) = deprecated::syntax_span(syntax)?;
        Some(self.original_offset(start))
    }

    /// [`Self::syntax_original_offset`] for a normalized command-local byte.
    fn original_offset(&self, start: usize) -> BytePos {
        let local = BytePos(start);
        match &self.source_scope.source_site {
            Some(site) => site
                .syntax_offset(local)
                .map(|norm| BytePos(site.view.to_original(norm).0.saturating_sub(site.offset.0)))
                .unwrap_or(local),
            None => local,
        }
    }

    pub(super) fn with_syntax_offset(
        &self,
        error: NatDefinitionElabError,
        syntax: &Syntax,
    ) -> NatDefinitionElabError {
        let Some(offset) = self.syntax_original_offset(syntax) else {
            return error;
        };
        match error {
            NatDefinitionElabError::Inference(SourceInferenceError::UnknownConstant(name)) => {
                failure(SourceInferenceError::UnknownConstantAt {
                    name,
                    offset: Some(offset),
                    note: None,
                })
            }
            NatDefinitionElabError::Inference(SourceInferenceError::UnknownConstantAt {
                name,
                offset: existing,
                note,
            }) => failure(SourceInferenceError::UnknownConstantAt {
                name,
                offset: existing.or(Some(offset)),
                note,
            }),
            NatDefinitionElabError::Inference(SourceInferenceError::UnknownMemberConstant(
                name,
            )) => failure(SourceInferenceError::UnknownMemberConstantAt { name, offset }),
            NatDefinitionElabError::Inference(SourceInferenceError::InvalidFieldType(
                mut refusal,
            )) => {
                if refusal.offset.is_none() {
                    refusal.offset = Some(offset);
                }
                failure(SourceInferenceError::InvalidFieldType(refusal))
            }
            other => other,
        }
    }

    fn constant(&mut self, name: &Name) -> Result<Typed, NatDefinitionElabError> {
        if let Some(reference) = self
            .mutual_structural_member
            .as_ref()
            .and_then(|member| member.target(name))
        {
            return Ok(reference.clone());
        }
        // A mutual well-founded member's peers are the group's private recursive
        // references, however they are spelled, never the group's header locals.
        if let Some(recursion) = &self.well_founded
            && recursion.is_mutual()
            && let Some(reference) = recursion.target(name)
        {
            if recursion.proving {
                return Err(failure(SourceInferenceError::Recursion(
                    recursion::RecursionError::RecursionInDecreasingProof,
                )));
            }
            return Ok(reference.clone());
        }
        if let Some(term) = self.partial_group_reference(name)? {
            return Ok(term);
        }
        if !self.txn.env.contains(name) {
            self.realize_fun_ind_theorem(name)?;
        }
        let Some(info) = self.txn.env.find(name).cloned() else {
            return Err(self.missing_equation_theorem(name)?);
        };
        self.note_resolved_recursor(name, &info)?;
        let base = info.constant_val();
        let mut levels = Vec::new();
        for _ in &base.level_params {
            levels.push(self.level()?);
        }
        let type_ = self.instantiate_params(&base.type_, &base.level_params, &levels)?;
        Ok(Typed {
            value: Expr::const_(name.clone(), levels),
            type_,
        })
    }

    /// `sorry` at `type_`, as the pin elaborates it (`elabSorry`, `Lean/Elab/BuiltinNotation.lean`;
    /// `mkLabeledSorry type (synthetic := false) (unique := true)`, `Lean/Meta/Sorry.lean`):
    /// `sorryAx (Lean.Name → type_) false tag`. The tag makes every `sorry` a different term, so
    /// two of them are never definitionally equal. The pin's tag is the module, the source range
    /// and a fresh macro scope; this one is the source byte range plus a counter, so the term is
    /// the pin's up to that label. Without `Lean.Name` and `sorryAx` the pin aborts the command;
    /// here it is refused, naming the missing constant.
    fn labeled_sorry(
        &mut self,
        syntax: &Syntax,
        type_: Expr,
        synthetic: bool,
    ) -> Result<Typed, NatDefinitionElabError> {
        let name = |components: &[&str]| Name::from_components(components.iter().copied());
        let synthetic = name(&["Bool", if synthetic { "true" } else { "false" }]);
        for required in [
            name(&["sorryAx"]),
            name(&["Lean", "Name"]),
            name(&["Lean", "Name", "anonymous"]),
            name(&["Lean", "Name", "str"]),
            name(&["Lean", "Name", "num"]),
            synthetic.clone(),
        ] {
            if !self.txn.env.contains(&required) {
                return Err(failure(SourceInferenceError::UnknownConstant(required)));
            }
        }
        let name_type = Expr::const_(name(&["Lean", "Name"]), Vec::new());
        let labeled = Expr::forall_e(
            Name::str(Name::anonymous(), "tag"),
            name_type,
            type_.clone(),
            BinderInfo::Default,
        );
        let sort = match self.known_type(&labeled)? {
            Some(sort) => self.whnf(&sort)?,
            None => return Err(failure(SourceInferenceError::ExpectedType)),
        };
        let ExprNode::Sort { level } = sort.node() else {
            return Err(failure(SourceInferenceError::ExpectedType));
        };
        let nat = |value: u64| Expr::lit(Literal::Nat(fln_core::expr::NatLit::from_u64(value)));
        let info = match syntax {
            Syntax::Node { args, .. } => args
                .first()
                .map_or(fln_syntax::source::SourceInfo::None, Syntax::info),
            _ => syntax.info(),
        };
        let counter = self.next;
        self.fresh_name()?;
        let mut tag = Expr::app(
            Expr::app(
                Expr::const_(name(&["Lean", "Name", "str"]), Vec::new()),
                Expr::const_(name(&["Lean", "Name", "anonymous"]), Vec::new()),
            ),
            Expr::lit(Literal::Str("_sorry".to_owned())),
        );
        let positions = [
            info.pos(false).map(|pos| pos.0 as u64),
            info.end_pos(false).map(|pos| pos.0 as u64),
        ];
        for component in positions.into_iter().flatten().chain([counter]) {
            tag = Expr::app(
                Expr::app(
                    Expr::const_(name(&["Lean", "Name", "num"]), Vec::new()),
                    tag,
                ),
                nat(component),
            );
        }
        let value = Expr::app(
            Expr::app(
                Expr::app(
                    Expr::const_(name(&["sorryAx"]), vec![level.clone()]),
                    labeled,
                ),
                Expr::const_(synthetic, Vec::new()),
            ),
            tag,
        );
        Ok(Typed { value, type_ })
    }

    fn atom(
        &mut self,
        syntax: &Syntax,
        expected: Option<&Expr>,
    ) -> Result<Typed, NatDefinitionElabError> {
        let term = self.atom_without_reference(syntax, expected)?;
        self.record_reference(syntax, &term)?;
        Ok(term)
    }

    fn atom_without_reference(
        &mut self,
        syntax: &Syntax,
        expected: Option<&Expr>,
    ) -> Result<Typed, NatDefinitionElabError> {
        if let Some(literal) = self.character_literal(syntax)? {
            return Ok(literal);
        }
        if let Some(literal) = self.numeric_literal(syntax, expected)? {
            return Ok(literal);
        }
        if let Syntax::Node { kind, args, .. } = syntax {
            if kind == &parser_kind(&["Term", "defaultOrOfNonempty"]) {
                return self.default_or_of_nonempty(args, expected);
            }
            if kind == &parser_kind(&["Term", "dotIdent"]) {
                return self.dotted_identifier(args, expected);
            }
            if kind == &parser_kind(&["Term", "cdot"]) {
                return Err(failure(SourceInferenceError::CdotOutsideParentheses));
            }
            // `notation "∅" => EmptyCollection.emptyCollection` (`Init/Core.lean:581`): the
            // constant, whose implicit type and instance the caller inserts.
            if kind == &Name::from_components(["term∅"]) {
                let [symbol] = args.as_slice() else {
                    return Err(failure(SourceInferenceError::Scope));
                };
                expect_atom(symbol, "∅", "empty collection")?;
                return self.constant(&Name::from_components([
                    "EmptyCollection",
                    "emptyCollection",
                ]));
            }
            if kind == &parser_kind(&["Term", "quotedName"]) {
                return self.quoted_name(args);
            }
            if kind == &parser_kind(&["Term", "doubleQuotedName"]) {
                return self.double_quoted_name(args);
            }
            if kind == &parser_kind(&["Term", "completion"])
                || kind == &parser_kind(&["Term", "pipeCompletion"])
            {
                let dot = args.get(1).and_then(|dot| self.syntax_original_offset(dot));
                return Err(failure(SourceInferenceError::DanglingDot(dot)));
            }
            if kind == &parser_kind(&["Term", "syntheticHole"]) {
                let [question, label] = args.as_slice() else {
                    return Err(failure(SourceInferenceError::Scope));
                };
                expect_atom(question, "?", "synthetic hole")?;
                let name = match label {
                    Syntax::Atom { val, .. } if val == "_" => None,
                    Syntax::Ident { val, .. } if !val.is_anonymous() => Some(val.clone()),
                    _ => return Err(failure(SourceInferenceError::Scope)),
                };
                return self.synthetic_proof_hole(name, expected);
            }
            if kind == &parser_kind(&["Term", "hole"]) {
                let [hole] = args.as_slice() else {
                    return Err(failure(SourceInferenceError::Scope));
                };
                expect_atom(hole, "_", "placeholder")?;
                let calc_hint = self
                    .calc_leading_hole
                    .take_if(|(addr, _)| *addr == std::ptr::from_ref(syntax).addr())
                    .map(|(_, ty)| ty);
                if self.placeholders_are_goals() {
                    return self.synthetic_proof_hole(None, calc_hint.as_ref().or(expected));
                }
                let type_ = match calc_hint {
                    Some(hint) => {
                        if let Some(expected) = expected {
                            self.constrain_type(&hint, expected)?;
                        }
                        hint
                    }
                    None => match expected {
                        Some(type_) => type_.clone(),
                        None => {
                            let level = self.level()?;
                            self.hole(Expr::sort(level))?
                        }
                    },
                };
                return Ok(Typed {
                    value: self.hole(type_.clone())?,
                    type_,
                });
            }
            if kind == &parser_kind(&["Term", "sorry"]) {
                let [keyword] = args.as_slice() else {
                    return Err(failure(SourceInferenceError::Scope));
                };
                expect_atom(keyword, "sorry", "sorry")?;
                let type_ = match expected {
                    Some(type_) => type_.clone(),
                    None => {
                        let level = self.level()?;
                        self.hole(Expr::sort(level))?
                    }
                };
                return self.labeled_sorry(syntax, type_, false);
            }
            let level = if kind == &parser_kind(&["Term", "type"]) {
                Some(self.source_sort(args, true)?)
            } else if kind == &parser_kind(&["Term", "sort"]) {
                Some(self.source_sort(args, false)?)
            } else if kind == &parser_kind(&["Term", "explicitUniv"]) {
                return self.explicit_universes(args);
            } else if kind == &parser_kind(&["Term", "prop"]) {
                let [keyword] = args.as_slice() else {
                    return Err(failure(SourceInferenceError::Scope));
                };
                expect_atom(keyword, "Prop", "proposition universe")?;
                Some(Level::zero())
            } else {
                None
            };
            if let Some(level) = level {
                let type_ = Expr::sort(
                    level
                        .clone()
                        .succ()
                        .map_err(|_| failure(SourceInferenceError::Scope))?,
                );
                return Ok(Typed {
                    value: Expr::sort(level),
                    type_,
                });
            }
        }
        if let Syntax::Ident {
            info,
            raw_val,
            val: name,
            ..
        } = syntax
        {
            if name.is_anonymous() {
                return Err(NatDefinitionElabError::AnonymousReferenceName);
            }
            let synthetic_root = scope::is_root_qualified(name)
                && !matches!(info, fln_syntax::source::SourceInfo::Original { .. })
                && raw_val.span().is_empty();
            let column = self.matrix_field_aliases.get(name).cloned();
            let name = column.as_ref().unwrap_or(name);
            if let Some(local) = self
                .txn
                .lctx
                .decls()
                .iter()
                .rev()
                .find(|local| &local.user_name == name)
            {
                return Ok(Typed {
                    value: self
                        .matrix_aliases
                        .get(&local.id)
                        .cloned()
                        .unwrap_or_else(|| Expr::fvar(local.id.clone())),
                    type_: local.type_.clone(),
                });
            }
            // A template's name (macro-scoped) is a global once its scopes are erased, unless a
            // prefix of it, with its scopes, names a local the template bound.
            let hygienic = name.has_macro_scopes();
            let preresolved = matches!(syntax, Syntax::Ident { preresolved, .. }
                if preresolved.iter().any(|entry| matches!(entry, fln_syntax::tree::Preresolved::Decl { .. })));
            if (hygienic || preresolved)
                && !scope::is_root_qualified(name)
                && let Some(term) = self.hygienic_record_field(name, expected, syntax)?
            {
                return Ok(term);
            }
            if preresolved
                && let Some(term) = self
                    .captured_section_reference(syntax, expected)
                    .map_err(|error| self.with_syntax_offset(error, syntax))?
            {
                return Ok(term);
            }
            let (resolved, explicit_target) = if column.is_some() && !preresolved {
                (self.resolve_source_name(name)?, false)
            } else {
                self.resolve_identifier_name(syntax)
                    .map_err(|error| self.with_syntax_offset(error, syntax))?
            };
            let resolved = resolved.unwrap_or_else(|| name.erase_macro_scopes());
            // The fallback to the name as written must not reach a seed constant the pin
            // does not have: resolution already refused it (`source_unreachable`), and the
            // direct lookup below would otherwise find it anyway.
            if crate::seed::protected::source_unreachable(&resolved) {
                return Err(self.with_syntax_offset(
                    failure(SourceInferenceError::UnknownConstant(resolved.clone())),
                    syntax,
                ));
            }
            if !scope::is_root_qualified(name)
                && !hygienic
                && !explicit_target
                && let Some(local) = self.txn.lctx.find_by_user_name(&resolved)
            {
                return Ok(Typed {
                    value: self
                        .matrix_aliases
                        .get(&local.id)
                        .cloned()
                        .unwrap_or_else(|| Expr::fvar(local.id.clone())),
                    type_: local.type_.clone(),
                });
            }
            let private_reference_allowed = !scope::is_root_qualified(name) && !explicit_target;
            if private_reference_allowed
                && let Some(reference) = self.predefinition_reference(&resolved)
            {
                self.refuse_reference_metadata();
                return Ok(reference);
            }
            let name = &resolved;
            if let Some(reference) = self
                .partial
                .as_ref()
                .and_then(|state| state.reference.as_ref())
                && &reference.name == name
            {
                let term = reference.term.clone();
                self.refuse_reference_metadata();
                return Ok(term);
            }
            if private_reference_allowed
                && let Some(recursion) = &self.recursion
                && &recursion.name == name
            {
                let term = recursion.reference.clone();
                self.refuse_reference_metadata();
                return Ok(term);
            }
            if private_reference_allowed
                && let Some(recursion) = &self.well_founded
                && let Some(reference) = recursion.target(name)
            {
                if recursion.proving {
                    return Err(failure(SourceInferenceError::Recursion(
                        recursion::RecursionError::RecursionInDecreasingProof,
                    )));
                }
                let term = reference.clone();
                self.refuse_reference_metadata();
                return Ok(term);
            }
            let mut resolved = name.clone();
            if !self.txn.env.contains(name) {
                if let Some(term) = self
                    .qualified_record_field(name, expected, Some(syntax))
                    .map_err(|error| self.with_syntax_offset(error, syntax))?
                {
                    return Ok(term);
                }
                if name == &Name::from_components(["true"]) {
                    resolved = Name::from_components(["Bool", "true"]);
                }
                if name == &Name::from_components(["false"]) {
                    resolved = Name::from_components(["Bool", "false"]);
                }
            }
            self.note_deprecated_identifier(&resolved, syntax)?;
            return match self.constant(&resolved) {
                Ok(term) => Ok(term),
                Err(NatDefinitionElabError::Inference(SourceInferenceError::UnknownConstant(
                    missing,
                ))) if synthetic_root => {
                    let stripped = scope::strip_root_prefix(&missing).unwrap_or(missing);
                    Err(self.with_syntax_offset(
                        failure(SourceInferenceError::UnknownMemberConstant(stripped)),
                        syntax,
                    ))
                }
                Err(NatDefinitionElabError::Inference(SourceInferenceError::UnknownConstant(
                    missing,
                ))) => {
                    let note = self.auto_bound_private_note(&missing)?;
                    let offset = self.syntax_original_offset(syntax);
                    let err = failure(match (offset, note) {
                        (None, None) => SourceInferenceError::UnknownConstant(missing.clone()),
                        (offset, note) => SourceInferenceError::UnknownConstantAt {
                            name: missing.clone(),
                            offset,
                            note,
                        },
                    });
                    if self.in_auto_bound_header
                        && self.can_defer_dotted_auto_implicit(name, &missing)?
                    {
                        if self.header_deferred_error.is_none() {
                            self.header_deferred_error = Some(err);
                        }
                        return self.header_deferred_placeholder(expected);
                    }
                    Err(err)
                }
                Err(error) => Err(self.with_syntax_offset(error, syntax)),
            };
        }
        let value = elaborate_atom(syntax, &[], true, Some(&self.txn.env))?;
        let type_ = match value.node() {
            ExprNode::Lit {
                literal: Literal::Nat(_),
            } => nat_const(),
            ExprNode::Lit {
                literal: Literal::Str(_),
            } => {
                // A string literal needs the global type, even if a header
                // auto-bound a local parameter with the same spelling.
                let string = Name::from_components(["String"]);
                if !self.txn.env.contains(&string) {
                    return Err(self.with_syntax_offset(
                        failure(SourceInferenceError::UnknownMemberConstant(string)),
                        syntax,
                    ));
                }
                string_const()
            }
            _ => return Err(failure(SourceInferenceError::ExpectedType)),
        };
        Ok(Typed { value, type_ })
    }

    fn whnf(&mut self, expr: &Expr) -> Result<Expr, NatDefinitionElabError> {
        let transparency = self.ambient_transparency(UnificationTransparency::Default);
        self.whnf_with_transparency(expr, transparency, true)
    }

    /// `` `a.b `` (`Term.quotedName`): the pin's `elabQuotedName` is `toExpr` of the literal's
    /// name. A name literal's components are all strings (`String.toName`); `«…»` escapes one.
    fn quoted_name(&mut self, args: &[Syntax]) -> Result<Typed, NatDefinitionElabError> {
        let [literal] = args else {
            return Err(failure(SourceInferenceError::Scope));
        };
        let parts = expect_node(
            literal,
            &Name::str(Name::anonymous(), "name"),
            1,
            "name literal",
        )?;
        let Syntax::Atom { val, .. } = &parts[0] else {
            return Err(failure(SourceInferenceError::Scope));
        };
        let Some(body) = val.strip_prefix('`') else {
            return Err(failure(SourceInferenceError::Scope));
        };
        let mut components = Vec::new();
        let mut current = String::new();
        let mut escaped = false;
        for character in body.chars() {
            match character {
                '«' if !escaped => escaped = true,
                '»' if escaped => escaped = false,
                '.' if !escaped => components.push(std::mem::take(&mut current)),
                _ => current.push(character),
            }
        }
        components.push(current);
        if escaped || components.iter().any(String::is_empty) {
            return Err(failure(SourceInferenceError::Scope));
        }
        self.name_value(&Name::from_components(
            components.iter().map(String::as_str),
        ))
    }

    /// ``` ``c ``` (`Term.doubleQuotedName`): `toExpr` of the one constant `c` names here, looking
    /// past locals and allowing private ones (`elabDoubleQuotedName`, vendored
    /// Lean/Elab/BuiltinTerm.lean:258-263).
    fn double_quoted_name(&mut self, args: &[Syntax]) -> Result<Typed, NatDefinitionElabError> {
        let [first, second, id @ Syntax::Ident { val, .. }] = args else {
            return Err(failure(SourceInferenceError::Scope));
        };
        expect_atom(first, "`", "double-quoted name")?;
        expect_atom(second, "`", "double-quoted name")?;
        let resolved = match self.resolve_global_source_candidates(val)? {
            Ok(resolved) => resolved.unwrap_or_else(|| val.clone()),
            Err(candidates) => {
                return Err(self.with_syntax_offset(
                    failure(SourceInferenceError::NameScope(
                        scope::ScopeError::Ambiguous(val.clone(), candidates),
                    )),
                    id,
                ));
            }
        };
        let resolved = scope::strip_root_prefix(&resolved).unwrap_or(resolved);
        if !self.txn.env.contains(&resolved) {
            return Err(self.with_syntax_offset(
                failure(SourceInferenceError::UnknownMemberConstant(resolved)),
                id,
            ));
        }
        self.name_value(&resolved)
    }

    /// `toExpr` of a name (`Name.toExprAux`, vendored Lean/ToExpr.lean): `Lean.Name.mkStrN "a" "b"`
    /// for one to eight string components, otherwise `Lean.Name.str` and `Lean.Name.num` from
    /// `Lean.Name.anonymous`.
    fn name_value(&mut self, name: &Name) -> Result<Typed, NatDefinitionElabError> {
        let constant = |label: &str| Name::from_components(["Lean", "Name", label]);
        let mut parts = Vec::new();
        let mut rest = name;
        while let Some(parent) = rest.parent_ref() {
            self.tick()?;
            parts.push(rest);
            rest = parent;
        }
        parts.reverse();
        let simple = (1..=8).contains(&parts.len())
            && parts
                .iter()
                .all(|part| matches!(part.leaf_view(), fln_core::name::LeafView::Str(_)));
        let mut value = if simple {
            self.constant(&constant(&format!("mkStr{}", parts.len())))?
                .value
        } else {
            self.constant(&constant("anonymous"))?.value
        };
        for part in parts {
            let (function, component) = match part.leaf_view() {
                fln_core::name::LeafView::Str(text) => {
                    ("str", Expr::lit(Literal::Str(text.to_owned())))
                }
                fln_core::name::LeafView::Num(number) if !part.component_overflowed() => {
                    // `toExpr` of a `Nat` is `OfNat.ofNat Nat n (instOfNatNat n)`.
                    let literal = Expr::lit(Literal::Nat(fln_core::expr::NatLit::from_u64(number)));
                    let nat = Expr::const_(Name::from_components(["Nat"]), Vec::new());
                    let instance = Expr::app(
                        self.constant(&Name::from_components(["instOfNatNat"]))?
                            .value,
                        literal.clone(),
                    );
                    let numeral = Expr::const_(
                        Name::from_components(["OfNat", "ofNat"]),
                        vec![Level::zero()],
                    );
                    let numeral = [nat, literal, instance]
                        .into_iter()
                        .fold(numeral, Expr::app);
                    ("num", numeral)
                }
                _ => return Err(failure(SourceInferenceError::Scope)),
            };
            value = if simple {
                Expr::app(value, component)
            } else {
                let function = self.constant(&constant(function))?.value;
                Expr::app(Expr::app(function, value), component)
            };
        }
        Ok(Typed {
            value,
            type_: Expr::const_(Name::from_components(["Lean", "Name"]), Vec::new()),
        })
    }

    fn whnf_with_transparency(
        &mut self,
        expr: &Expr,
        transparency: UnificationTransparency,
        zeta_delta: bool,
    ) -> Result<Expr, NatDefinitionElabError> {
        self.reduce_source_head(expr, transparency, zeta_delta)
    }

    /// Enough type reconstruction to generate the universe side of an implicit
    /// type assignment. This is a constraint producer, not a trusted checker.
    fn leaf_type(&mut self, expression: &Expr) -> Result<Option<Expr>, NatDefinitionElabError> {
        let expression = self.instantiate(expression)?;
        match expression.node() {
            ExprNode::Sort { level } => Ok(Some(Expr::sort(
                level
                    .clone()
                    .succ()
                    .map_err(|_| failure(SourceInferenceError::Scope))?,
            ))),
            ExprNode::MVar { id } => Ok(self.txn.mvars.get_decl(id).map(|decl| decl.type_.clone())),
            ExprNode::FVar { id } => Ok(self.txn.lctx.find(id).map(|local| local.type_.clone())),
            ExprNode::Const { name, levels } => {
                let Some(info) = self.txn.env.find(name).cloned() else {
                    return Ok(None);
                };
                let base = info.constant_val();
                Ok(Some(self.instantiate_params(
                    &base.type_,
                    &base.level_params,
                    levels,
                )?))
            }
            ExprNode::Lit {
                literal: Literal::Nat(_),
            } => Ok(Some(nat_const())),
            ExprNode::Lit {
                literal: Literal::Str(_),
            } => Ok(Some(string_const())),
            _ => Ok(None),
        }
    }

    fn constrain_type(
        &mut self,
        actual: &Expr,
        expected: &Expr,
    ) -> Result<(), NatDefinitionElabError> {
        // Ordinary type conversion preserves irreducibility, including beneath
        // dictionary projections. Instance matching keeps its narrower policy.
        let actual = self.instantiate(actual)?;
        let expected = self.instantiate(expected)?;
        // A side headed by a hole is unified with the other side as written, as
        // the pin's `isDefEq` does (vendored `Lean/Meta/ExprDefEq.lean`): its
        // first-order approximation unfolds that side one definition at a time,
        // so `?f ?α =?= N` with `abbrev N := Id Nat` gives `?f := Id`, where
        // reducing `N` to `Nat` first leaves nothing to align.
        let hole_headed = |expr: &Expr| {
            let mut head = expr;
            while let ExprNode::App { f, .. } = head.node() {
                head = f;
            }
            matches!(head.node(), ExprNode::MVar { .. })
        };
        // Two definition applications, with a hole on either side, go to the
        // unifier as written. Its `lazy_delta` unfolds one step at a time and
        // `try_definition_congruence` compares arguments once heads align
        // (e.g. `ShareCommonM σ α` unfolds to `ShareCommonT σ Id α` / `StateT`
        // to meet `ShareCommonT ?σ ?m ?α` without unfolding `StateT` and `Id`,
        // and `h : a < 4` meets `@LT.lt ?α ?inst ?x 4` before unfolding `<`).
        let unreduced = (actual.has_expr_mvar() || expected.has_expr_mvar())
            && self.both_definition_applications(&actual, &expected);
        // Assign an unknown expected type before reducing the actual carrier.
        // This includes dependent projection applications: unfolding their
        // semireducible receiver here can change later instance selection.
        let actual = if unreduced || hole_headed(&expected) {
            actual
        } else {
            self.whnf(&actual)?
        };
        // Preserve the original target for the reverse assignment as well.
        let expected = if unreduced || hole_headed(&actual) {
            expected
        } else {
            self.whnf(&expected)?
        };
        // An unknown argument cannot change a rigid type head. Deferring
        // `List ?α = Nat` here can turn a postponed field error into an
        // unrelated unsolved hole and let a tactic choose another branch.
        if (actual.has_expr_mvar() || expected.has_expr_mvar())
            && let Some((actual, expected)) = self.distinct_rigid_shapes(&actual, &expected)
        {
            return Err(failure(SourceInferenceError::TypeMismatch {
                actual,
                expected,
            }));
        }
        self.constrain(&actual, &expected)
    }

    /// Whether `left` and `right` are both applications headed by definitions,
    /// so the unifier's `lazy_delta` + `try_definition_congruence` can align
    /// them before unfolding their shared carrier (`StateT`, `LT.lt`, …).
    fn both_definition_applications(&self, left: &Expr, right: &Expr) -> bool {
        let is_def_app = |expr: &Expr| {
            let ExprNode::App { f, .. } = expr.node() else {
                return false;
            };
            let mut head = f;
            while let ExprNode::App { f, .. } = head.node() {
                head = f;
            }
            matches!(
                head.node(),
                ExprNode::Const { name, .. }
                    if matches!(
                        self.txn.env.find(name),
                        Some(fln_env::constants::ConstantInfo::Defn(_))
                    )
            )
        };
        is_def_app(left) && is_def_app(right)
    }

    fn check_scoped_equation(
        &mut self,
        actual: &Expr,
        expected: &Expr,
    ) -> Result<(), NatDefinitionElabError> {
        self.check_attempt_equation(actual, expected)?;
        // Under a transparency the ambient tactic scope lowers, the pin's `isDefEq` unfolds
        // no more than it allows; the kernel's conversion below would unfold every
        // definition that is not irreducible.
        if self.tactic_transparency.is_some() {
            let budget = self.ambient_budget(UnificationTransparency::Default);
            return self
                .txn
                .unify(actual, expected, budget)
                .map(|report| assert!(report.awakened.is_empty(), "private source queue"))
                .map_err(|problem| failure(SourceInferenceError::Unification(Box::new(problem))));
        }
        // Kernel admission unfolds definitions that ordinary elaboration must
        // leave opaque. Check closed equations at Default as well; otherwise
        // explicit proof arguments and carrier conversions bypass inference.
        // The restricted fallback also closes opaque locals as parameters.
        match self.coercion_conversion(actual, expected)? {
            coercions::Conversion::Equal => Ok(()),
            coercions::Conversion::Refuted(verdict) => Err(failure(
                SourceInferenceError::ConversionRefused(Box::new(verdict)),
            )),
            coercions::Conversion::Deferred => {
                Err(failure(SourceInferenceError::Unification(Box::new(
                    UnificationError::Deferred(UnificationDeferred::UnsupportedEquation),
                ))))
            }
        }
    }

    fn constrain(&mut self, actual: &Expr, expected: &Expr) -> Result<(), NatDefinitionElabError> {
        let actual = self.instantiate(actual)?;
        let expected = self.instantiate(expected)?;
        if !actual.has_expr_mvar()
            && !expected.has_expr_mvar()
            && !actual.has_level_mvar()
            && !expected.has_level_mvar()
        {
            self.check_scoped_equation(&actual, &expected)?;
            // Final admission still independently checks the declaration under
            // the kernel's ordinary, unrestricted conversion policy.
            return Ok(());
        }
        // One term on both sides says nothing about its holes.
        if actual == expected {
            return self.flush(false);
        }
        let sides = (actual, expected);
        // Two sorts are equal where their universes are, and so are the sorts above them.
        let relates_sorts = relates_sorts(&sides);
        self.equations
            .push(SourceEquation::inference(sides.0.clone(), sides.1.clone()));
        if !relates_sorts
            && let (Some(left), Some(right)) =
                (self.known_type(&sides.0)?, self.known_type(&sides.1)?)
        {
            // A local's declared type may still be an expression hole already
            // assigned to `Sort ?u`. Expose that assignment before deciding
            // whether its universe needs an inference equation (HEq.refl's
            // auto-bound carrier is such a local). Queue it *after* `(actual,
            // expected)` so structural carrier alignment (e.g.
            // `StateT.{?u, ?u} =?= StateT.{?u1, ?u2}`) equates component levels
            // directly instead of prematurely assigning `?u := max ?u1 ?u2`
            // from aggregate result sorts (`Type (max ?u1 ?u2)`).
            let left = self.instantiate(&left)?;
            let right = self.instantiate(&right)?;
            if (left.has_level_mvar() || right.has_level_mvar()) && left != right {
                self.equations.push(SourceEquation::inference(left, right));
            }
        }
        self.flush(false)
    }

    /// Keep the abbreviation-only solution when it succeeds: eagerly unfolding
    /// named types can change later instance selection. Only ordinary typing
    /// equations that defer or encounter a syntactic occurs check receive one
    /// default-transparency conversion retry. For example, ?A = Id ?A is reflexive
    /// after delta reduction, not a cyclic assignment. A real cycle still fails
    /// the unchanged occurs check on the retry. Both attempts are transactional
    /// and retain spent work; resource failures and selection queries never retry.
    fn unify_source_batch(
        &mut self,
        pairs: &[(Expr, Expr)],
        allow_delta: bool,
    ) -> Result<(), UnificationError> {
        let mut first = self.ambient_budget(UnificationTransparency::Abbreviations);
        let retry = self.ambient_budget(UnificationTransparency::Default);
        if allow_delta && retry.transparency != first.transparency {
            first.defer_delta_record_eta = true;
        }
        let mut result = self.txn.unify_many_with(pairs, first, &|| false);
        if allow_delta && retry.transparency != first.transparency && retries_with_delta(&result) {
            result = self.txn.unify_many_with(pairs, retry, &|| false);
        }
        result.map(|report| assert!(report.awakened.is_empty(), "private source queue"))
    }

    /// Apply the current tactic scope to an ordinary elaboration or tactic query.
    /// The reducible/instances/none scopes cap unfolding; `with_unfolding_all` raises
    /// an ordinary `Default` request to `SafeDefinitions` (the pin's `withTransparency
    /// .all`, vendored src/Lean/Elab/Tactic/ElabTerm.lean). Explicitly narrower requests
    /// keep their own mode, including the simplifier's reducible closer. Instance
    /// selection and rewrite matching also retain their own transparency.
    pub(in crate::source) fn ambient_transparency(
        &self,
        requested: UnificationTransparency,
    ) -> UnificationTransparency {
        match self.tactic_transparency {
            Some(UnificationTransparency::SafeDefinitions)
                if requested == UnificationTransparency::Default =>
            {
                UnificationTransparency::SafeDefinitions
            }
            Some(cap) if cap < requested => cap,
            _ => requested,
        }
    }

    /// An ordinary query's budget at the mode selected by [`Self::ambient_transparency`].
    /// Under a cap the pin's `isDefEq` still compares Nat offsets and literals before
    /// reducing (`isDefEqOffsetNat`, vendored Lean/Meta/ExprDefEq.lean), which this engine
    /// otherwise reaches by unfolding `Nat.add` at default transparency.
    pub(in crate::source) fn ambient_budget(
        &self,
        requested: UnificationTransparency,
    ) -> UnificationBudget {
        let mut budget = UnificationBudget::new(self.kernel);
        budget.transparency = self.ambient_transparency(requested);
        budget.solve_self_max = true;
        if self.tactic_transparency.is_some() {
            budget.offset_constraints = true;
        }
        budget
    }

    /// `unify_source_batch` for the pending source equations, where a batch
    /// stuck on one of this context's instance holes may synthesize it.
    fn unify_pending_batch(
        &mut self,
        pairs: &[(Expr, Expr)],
        allow_delta: bool,
        rewrite: bool,
    ) -> Result<Result<(), UnificationError>, NatDefinitionElabError> {
        self.unify_pending_batch_inner(pairs, allow_delta, rewrite, false)
    }

    fn unify_pending_batch_inner(
        &mut self,
        pairs: &[(Expr, Expr)],
        allow_delta: bool,
        rewrite: bool,
        allow_univ_approx: bool,
    ) -> Result<Result<(), UnificationError>, NatDefinitionElabError> {
        let mut budget = UnificationBudget::new(self.kernel);
        budget.solve_self_max = true;
        budget.infer_alias_levels = true;
        budget.direct_types = true;
        if rewrite {
            // A `rw` occurrence query is the pin's `kabstract` `isDefEq` under
            // `Rewrite.Config`: reducible transparency, offset constraints on.
            budget.transparency = UnificationTransparency::Abbreviations;
            budget.offset_constraints = true;
            if let Some(config) = self.simp_reductions {
                config.configure(&mut budget);
            }
        } else if !allow_delta {
            // A selection query (an instance candidate against its goal, including
            // `elabNumLit`'s `OfNat α n` goal from `Lean/Elab/BuiltinTerm.lean:229-248`)
            // is one `isDefEq` at the pin's `instances` transparency (vendored
            // `Lean/Meta/SynthInstance.lean` `tryResolve`, :356; configured at :879),
            // unfolding `implicitReducible` definitions such as `instOfNatNat`
            // (bead fln-gkhu) while keeping plain semireducible `def`s opaque
            // (bead fln-5efd).
            budget.transparency = UnificationTransparency::Instances;
        } else {
            budget = self.ambient_budget(UnificationTransparency::Abbreviations);
            budget.direct_types = true;
            budget.univ_approx = allow_univ_approx;
        }
        // Source annotations are erased at the pin, and pattern-matrix aliases
        // rename the discriminant local rather than inserting a user `let`.
        // Keep them as kernel typing obligations, but do not let disabled zeta
        // / zetaDelta prevent `simp` from matching through those synthetic lets.
        let strip_ascriptions = rewrite && self.simp_reductions.is_some_and(|config| !config.zeta);
        let strip_aliases = rewrite && !budget.zeta_delta && self.has_matrix_aliases();
        let stripped = if strip_ascriptions || strip_aliases {
            let mut stripped = Vec::with_capacity(pairs.len());
            for (left, right) in pairs {
                let mut left = left.clone();
                let mut right = right.clone();
                if strip_ascriptions {
                    left = self.without_source_ascriptions(&left)?;
                    right = self.without_source_ascriptions(&right)?;
                }
                if strip_aliases {
                    left = self.without_matrix_aliases(&left)?;
                    right = self.without_matrix_aliases(&right)?;
                }
                stripped.push((left, right));
            }
            Some(stripped)
        } else {
            None
        };
        let pairs = stripped.as_deref().unwrap_or(pairs);
        let first = budget.transparency;
        let mut retry = self.ambient_budget(UnificationTransparency::Default);
        if allow_delta && retry.transparency != first {
            budget.defer_delta_record_eta = true;
        }
        let mut result = self.unify_pending(pairs, budget)?;
        if allow_delta && !rewrite {
            retry.direct_types = true;
            retry.univ_approx = allow_univ_approx;
        }
        if rewrite && let Some(config) = self.simp_reductions {
            config.configure(&mut retry);
        }
        // There is nothing to unfold in a sort.
        if allow_delta
            && retry.transparency != first
            && retries_with_delta(&result)
            && !pairs.iter().all(relates_sorts)
        {
            result = self.unify_pending(pairs, retry)?;
        }
        Ok(result.map(|report| assert!(report.awakened.is_empty(), "private source queue")))
    }

    fn max_synth_pending_depth(&self) -> u64 {
        static OPTION: std::sync::LazyLock<Name> =
            std::sync::LazyLock::new(|| Name::from_components(["maxSynthPendingDepth"]));
        let default = u64::from(instances::MAX_SYNTH_PENDING_DEPTH);
        self.txn.options.get_nat(&OPTION, default)
    }

    /// One source unification request. A fixed point blocked on one of this
    /// context's instance holes may synthesize it and continue, as the pin's
    /// `isDefEq` calls `synthPending` (vendored Meta/ExprDefEq.lean
    /// `unstuckMVar`, Meta/SynthInstance.lean `synthPendingImp`), nested at most
    /// `maxSynthPendingDepth` deep. The outer error is the synthesis's own
    /// typed failure, exactly as `resolve_instances` would have returned it.
    fn unify_pending(
        &mut self,
        pairs: &[(Expr, Expr)],
        budget: UnificationBudget,
    ) -> Result<Result<UnificationReport, UnificationError>, NatDefinitionElabError> {
        if self.synth_pending_depth > self.max_synth_pending_depth()
            || (self
                .instance_goals
                .iter()
                .rev()
                .all(|id| self.txn.mvars.is_assigned(id))
                && self
                    .pending_synth_holes
                    .iter()
                    .all(|id| self.txn.mvars.is_assigned(id))
                && self.postponed_tactics.is_empty())
        {
            return Ok(self.txn.unify_many_with(pairs, budget, &|| false));
        }
        // The owner reads this context while the solver mutates the
        // transaction; it works on the solver's state, never on this copy.
        let detached = ElabTxn::new(Environment::new(), KVMap::new(), 0);
        let mut txn = std::mem::replace(&mut self.txn, detached);
        let mut owner = instances::PendingInstances::new(self);
        let result = txn.unify_many_with_pending(pairs, budget, &|| false, &mut owner);
        let fault = owner.into_fault();
        self.txn = txn;
        match fault {
            Some(fault) => Err(fault),
            None => Ok(result),
        }
    }

    /// Whether a pending equation mentions the local `id`, its metavariables instantiated.
    fn equations_mention(&mut self, id: &FVarId) -> Result<bool, NatDefinitionElabError> {
        for index in 0..self.equations.len() {
            self.tick()?;
            let (left, right) = self.equations[index].sides.clone();
            for side in [left, right] {
                let side = self.instantiate(&side)?;
                if side.has_fvar()
                    && side
                        .abstract_fvar(id, 0)
                        .map_err(|_| failure(SourceInferenceError::Scope))?
                        .has_loose_bvar(0)
                {
                    return Ok(true);
                }
            }
        }
        Ok(false)
    }

    /// A postponed tactic can leave an annotation awaiting instance synthesis
    /// outside the let that introduced one of its locals. Carry the same
    /// substitution as the result type across that boundary. Selection queries
    /// keep their own transparency policy.
    fn close_let_equations(
        &mut self,
        id: &FVarId,
        value: &Expr,
    ) -> Result<(), NatDefinitionElabError> {
        for index in 0..self.equations.len() {
            self.tick()?;
            if self.equations[index].policy != EquationPolicy::FinalAdmission {
                continue;
            }
            let mut sides = self.equations[index].sides.clone();
            for side in [&mut sides.0, &mut sides.1] {
                let term = self.instantiate(side)?;
                if term.has_fvar() {
                    let body = term
                        .abstract_fvar(id, 0)
                        .map_err(|_| failure(SourceInferenceError::Scope))?;
                    if body.has_loose_bvar(0) {
                        *side = self.substitute(&body, value)?;
                    }
                }
            }
            self.equations[index].sides = sides;
        }
        Ok(())
    }

    /// How many equations between sorts still wait. One whose universes have changed since waits
    /// no longer. None waits where the approximations of a final pass are allowed, beside a
    /// selection query, which is one batch, or while the holes of an enclosing scope are closed
    /// to assignment: it could be decided once that scope is open again.
    fn waiting_equations(&mut self, final_pass: bool) -> Result<usize, NatDefinitionElabError> {
        if !self.equations.iter().any(|equation| equation.waits) {
            return Ok(0);
        }
        let all_retried = final_pass
            || self.txn.universes.restricts_assignments()
            || self
                .equations
                .iter()
                .any(|equation| equation.policy.selects());
        let mut waiting = 0;
        for index in 0..self.equations.len() {
            if !self.equations[index].waits {
                continue;
            }
            self.tick()?;
            let sides = self.equations[index].sides.clone();
            let now = (self.instantiate(&sides.0)?, self.instantiate(&sides.1)?);
            if all_retried || now != sides {
                self.equations[index].waits = false;
                self.equations[index].sides = now;
            } else {
                waiting += 1;
            }
        }
        Ok(waiting)
    }

    fn flush(&mut self, final_pass: bool) -> Result<(), NatDefinitionElabError> {
        if !final_pass && self.flush_is_stalled() {
            return Ok(());
        }
        // The unifier instantiates the equations itself, so a goal solved under a closed binder
        // is put back into place before it reads them.
        if !self.bound_metavars.is_empty() {
            self.settle_bound_metavars()?;
        }
        loop {
            if self.equations.is_empty() {
                return Ok(());
            }
            self.tick()?;
            let waiting = self.waiting_equations(final_pass)?;
            if waiting == self.equations.len() {
                return Ok(());
            }
            let mut sorts_alone_left = false;
            if waiting != 0 {
                let ready: Vec<_> = self
                    .equations
                    .iter()
                    .filter(|equation| !equation.waits)
                    .map(|equation| equation.sides.clone())
                    .collect();
                match self.unify_pending_batch_inner(&ready, true, false, final_pass)? {
                    Ok(()) => {
                        self.equations.retain(|equation| equation.waits);
                        continue;
                    }
                    // What these assign may decide one that waits, and that in turn may decide
                    // the rest of these: all of them together, as follows.
                    Err(UnificationError::Deferred(_)) => {
                        sorts_alone_left = !ready.iter().any(relates_sorts);
                    }
                    Err(error) => {
                        return Err(failure(SourceInferenceError::Unification(Box::new(error))));
                    }
                }
            }
            let mut pairs = Vec::with_capacity(self.equations.len());
            for index in 0..self.equations.len() {
                self.tick()?;
                pairs.push(self.equations[index].sides.clone());
            }
            let allow_delta = self
                .equations
                .iter()
                .all(|equation| !equation.policy.selects());
            let rewrite = self
                .equations
                .iter()
                .any(|equation| equation.policy == EquationPolicy::RewriteSelection);
            let deferred =
                match self.unify_pending_batch_inner(&pairs, allow_delta, rewrite, final_pass)? {
                    Ok(()) => {
                        self.equations.clear();
                        return Ok(());
                    }
                    Err(error @ UnificationError::Deferred(_)) => error,
                    Err(error) => {
                        return Err(failure(SourceInferenceError::Unification(Box::new(error))));
                    }
                };
            // A failed selection query is a nonmatch, not a reason to replay
            // all of its rigid subequations. Keep the original atomic matcher
            // and its work cost; only ordinary source inference is resumed.
            if self
                .equations
                .iter()
                .any(|equation| equation.policy.selects())
            {
                return if final_pass {
                    Err(failure(SourceInferenceError::Unification(Box::new(
                        deferred,
                    ))))
                } else {
                    Ok(())
                };
            }
            // A stuck pure-universe equation (e.g. `Sort (max 1 ?u) =?= Sort (succ ?v)`
            // awaiting a later binder or result type) must not force unrelated
            // interdependent expression equations into isolated 1-by-1 solving,
            // where an early hole can be restricted against a local before its
            // sibling constraint fixes it. Solve non-Sort equations jointly first.
            let has_sort = self.equations.iter().any(|eq| relates_sorts(&eq.sides));
            let has_non_sort = self.equations.iter().any(|eq| !relates_sorts(&eq.sides));
            if has_sort && has_non_sort && !sorts_alone_left {
                let non_sort_pairs: Vec<(Expr, Expr)> = self
                    .equations
                    .iter()
                    .filter(|eq| !relates_sorts(&eq.sides))
                    .map(|eq| eq.sides.clone())
                    .collect();
                match self.unify_pending_batch_inner(
                    &non_sort_pairs,
                    allow_delta,
                    rewrite,
                    final_pass,
                )? {
                    Ok(()) => {
                        self.equations.retain(|eq| relates_sorts(&eq.sides));
                        continue;
                    }
                    Err(UnificationError::Deferred(_)) => {}
                    Err(error) => {
                        return Err(failure(SourceInferenceError::Unification(Box::new(error))));
                    }
                }
            }
            // An explicit opaque proof hole can postpone an entire batch, even
            // when an independent equation determines its argument type. Keep
            // the joint solver first (it handles interdependent assignments),
            // then publish individually K1-checked progress only inside this
            // private source transaction and retry the blocked obligations.
            let generation = self.txn.mvars.assignments().len() + self.txn.universes.len();
            let pending = std::mem::take(&mut self.equations);
            for mut equation in pending {
                self.tick()?;
                if equation.waits {
                    self.equations.push(equation);
                    continue;
                }
                let left = self.instantiate(&equation.sides.0)?;
                let right = self.instantiate(&equation.sides.1)?;
                if equation.policy == EquationPolicy::FinalAdmission
                    && !left.has_expr_mvar()
                    && !right.has_expr_mvar()
                    && !left.has_level_mvar()
                    && !right.has_level_mvar()
                {
                    self.check_scoped_equation(&left, &right)?;
                    // Exactly the same policy as `constrain`: once inference
                    // has finished, the retained source terms and annotations
                    // are obligations of the final ordinary K1 declaration.
                    continue;
                }
                match self.unify_pending_batch_inner(
                    &[(left.clone(), right.clone())],
                    !equation.policy.selects(),
                    equation.policy == EquationPolicy::RewriteSelection,
                    final_pass,
                )? {
                    Ok(()) => {}
                    Err(UnificationError::Deferred(_)) => {
                        equation.sides = (left, right);
                        self.equations.push(equation);
                    }
                    Err(error) => {
                        return Err(failure(SourceInferenceError::Unification(Box::new(error))));
                    }
                }
            }
            if self.equations.is_empty() {
                return Ok(());
            }
            if generation == self.txn.mvars.assignments().len() + self.txn.universes.len() {
                if self.solve_self_max_universe_equations(final_pass)? {
                    continue;
                }
                return if final_pass {
                    Err(failure(SourceInferenceError::Unification(Box::new(
                        deferred,
                    ))))
                } else {
                    for equation in &mut self.equations {
                        equation.waits = equation.policy == EquationPolicy::FinalAdmission
                            && relates_sorts(&equation.sides);
                    }
                    self.stalled_flush = Some(StalledFlush {
                        mvar_assignments: self.txn.mvars.assignments().clone(),
                        universe_assignments: self.txn.universes.assignments().clone(),
                        lctx: self.txn.lctx.clone(),
                        equations: self
                            .equations
                            .iter()
                            .map(|equation| (equation.sides.clone(), equation.policy))
                            .collect(),
                    });
                    Ok(())
                };
            }
        }
    }

    /// Mirror Lean 4's `solveSelfMax` (`Lean/Meta/LevelDefEq.lean:38-44, 116-118`) and
    /// `tryApproxSelfMax` (`LevelDefEq.lean:50-62, 137-139`) on stalled universe equations
    /// inside `Context::flush`. The low-level unifier keeps `CyclicUniverse` strict with no
    /// universe choices; source elaboration resolves `?m =?= max ?m v` via its exact MGU
    /// `?m := max ?n v` (and, at final pass, `u =?= max u ?m` via `?m := u`).
    fn solve_self_max_universe_equations(
        &mut self,
        allow_approx: bool,
    ) -> Result<bool, NatDefinitionElabError> {
        use fln_core::level::LevelView;

        fn level_contains_mvar(level: &Level, target: &LMVarId) -> bool {
            let mut stack = vec![level];
            while let Some(cur) = stack.pop() {
                match cur.view() {
                    LevelView::MVar(id) if id == target => return true,
                    LevelView::Succ(inner) => stack.push(inner),
                    LevelView::Max(a, b) | LevelView::IMax(a, b) => {
                        stack.push(b);
                        stack.push(a);
                    }
                    _ => {}
                }
            }
            false
        }

        fn strict_occurs_max(target: &LMVarId, level: &Level) -> bool {
            let mut stack = vec![level];
            while let Some(cur) = stack.pop() {
                match cur.view() {
                    LevelView::Max(a, b) => {
                        stack.push(b);
                        stack.push(a);
                    }
                    LevelView::MVar(id) if id == target => {}
                    _ => {
                        if level_contains_mvar(cur, target) {
                            return true;
                        }
                    }
                }
            }
            false
        }

        fn mk_max_args_diff(
            target: &LMVarId,
            level: &Level,
            initial: Level,
        ) -> Result<Level, NatDefinitionElabError> {
            let mut leaves = Vec::new();
            let mut stack = vec![level];
            while let Some(cur) = stack.pop() {
                match cur.view() {
                    LevelView::Max(a, b) => {
                        stack.push(b);
                        stack.push(a);
                    }
                    LevelView::MVar(id) if id == target => {}
                    _ => leaves.push(cur.clone()),
                }
            }
            let mut acc = initial;
            for leaf in leaves {
                acc = Level::try_smart_max(acc, leaf)
                    .map_err(|_| failure(SourceInferenceError::ResourceLimit))?;
            }
            Ok(acc)
        }

        fn dec_level(
            cx: &mut Context,
            level: &Level,
        ) -> Result<Option<Level>, NatDefinitionElabError> {
            enum Step<'a> {
                Visit(&'a Level),
                Join,
            }
            let mut stack = vec![Step::Visit(level)];
            let mut out: Vec<Level> = Vec::new();
            while let Some(step) = stack.pop() {
                cx.tick()?;
                match step {
                    Step::Visit(node) => match node.view() {
                        LevelView::Succ(inner) => out.push(inner.clone()),
                        LevelView::Max(a, b) => {
                            stack.push(Step::Join);
                            stack.push(Step::Visit(b));
                            stack.push(Step::Visit(a));
                        }
                        _ => return Ok(None),
                    },
                    Step::Join => {
                        let b = out.pop().expect("dec_level rhs");
                        let a = out.pop().expect("dec_level lhs");
                        out.push(
                            Level::max(a, b)
                                .map_err(|_| failure(SourceInferenceError::ResourceLimit))?,
                        );
                    }
                }
            }
            Ok(out.pop())
        }

        let mut expr_stack: Vec<(Expr, Expr, bool)> = Vec::new();
        for equation in &self.equations {
            if !equation.policy.selects() {
                expr_stack.push((equation.sides.0.clone(), equation.sides.1.clone(), false));
            }
        }
        let mut level_pairs: Vec<(Level, Level)> = Vec::new();
        while let Some((mut left, mut right, reduced)) = expr_stack.pop() {
            self.tick()?;
            if left.has_expr_mvar() || left.has_level_mvar() {
                left = self.instantiate(&left)?;
            }
            if right.has_expr_mvar() || right.has_level_mvar() {
                right = self.instantiate(&right)?;
            }
            while let ExprNode::MData { expr, .. } = left.node() {
                left = expr.clone();
            }
            while let ExprNode::MData { expr, .. } = right.node() {
                right = expr.clone();
            }
            match (left.node(), right.node()) {
                (ExprNode::Sort { level: l }, ExprNode::Sort { level: r }) => {
                    level_pairs.push((l.clone(), r.clone()));
                }
                (
                    ExprNode::Const {
                        name: n1,
                        levels: ls1,
                    },
                    ExprNode::Const {
                        name: n2,
                        levels: ls2,
                    },
                ) if n1 == n2 && ls1.len() == ls2.len() => {
                    for (l, r) in ls1.iter().zip(ls2) {
                        level_pairs.push((l.clone(), r.clone()));
                    }
                }
                (ExprNode::App { f: f1, a: a1 }, ExprNode::App { f: f2, a: a2 }) => {
                    expr_stack.push((a1.clone(), a2.clone(), false));
                    expr_stack.push((f1.clone(), f2.clone(), false));
                }
                (
                    ExprNode::ForallE {
                        binder_type: d1,
                        body: b1,
                        ..
                    },
                    ExprNode::ForallE {
                        binder_type: d2,
                        body: b2,
                        ..
                    },
                )
                | (
                    ExprNode::Lam {
                        binder_type: d1,
                        body: b1,
                        ..
                    },
                    ExprNode::Lam {
                        binder_type: d2,
                        body: b2,
                        ..
                    },
                ) => {
                    expr_stack.push((b1.clone(), b2.clone(), false));
                    expr_stack.push((d1.clone(), d2.clone(), false));
                }
                _ if !reduced
                    && !left.has_loose_bvars()
                    && !right.has_loose_bvars()
                    && !matches!(left.node(), ExprNode::MVar { .. })
                    && !matches!(right.node(), ExprNode::MVar { .. }) =>
                {
                    let l2 = self.whnf(&left)?;
                    let r2 = self.whnf(&right)?;
                    if l2 != left || r2 != right {
                        expr_stack.push((l2, r2, true));
                    }
                }
                _ => {}
            }
        }
        let mut normalized_pairs: Vec<(Level, Level)> = Vec::new();
        for (l, r) in level_pairs {
            self.tick()?;
            let mut a = self
                .txn
                .universes
                .instantiate(&l)
                .map_err(|err| {
                    failure(SourceInferenceError::Unification(Box::new(
                        UnificationError::Universe(err),
                    )))
                })?
                .normalize();
            let mut b = self
                .txn
                .universes
                .instantiate(&r)
                .map_err(|err| {
                    failure(SourceInferenceError::Unification(Box::new(
                        UnificationError::Universe(err),
                    )))
                })?
                .normalize();
            loop {
                self.tick()?;
                if let (Some(da), Some(db)) = (dec_level(self, &a)?, dec_level(self, &b)?) {
                    a = da.normalize();
                    b = db.normalize();
                } else {
                    break;
                }
            }
            if a == b {
                continue;
            }
            for (lhs, rhs) in [(&a, &b), (&b, &a)] {
                if let LevelView::MVar(id) = lhs.view()
                    && self.txn.universes.assignment_permitted(id)
                    && matches!(rhs.view(), LevelView::Max(_, _))
                    && level_contains_mvar(rhs, id)
                    && !strict_occurs_max(id, rhs)
                {
                    let fresh = self.level()?;
                    let replacement = mk_max_args_diff(id, rhs, fresh)?;
                    self.assign_level(id.clone(), replacement)?;
                    return Ok(true);
                }
            }
            normalized_pairs.push((a, b));
        }
        if allow_approx {
            for (a, b) in normalized_pairs {
                self.tick()?;
                for (lhs, rhs) in [(&a, &b), (&b, &a)] {
                    if let LevelView::Max(m1, m2) = rhs.view() {
                        for (other, cand) in [(m1, m2), (m2, m1)] {
                            if let LevelView::MVar(id) = cand.view()
                                && other == lhs
                                && self.txn.universes.assignment_permitted(id)
                                && !level_contains_mvar(lhs, id)
                            {
                                self.assign_level(id.clone(), lhs.clone())?;
                                return Ok(true);
                            }
                        }
                        if let LevelView::Max(u1, u2) = lhs.view() {
                            for (other, cand) in [(m1, m2), (m2, m1)] {
                                if let LevelView::MVar(id) = cand.view()
                                    && self.txn.universes.assignment_permitted(id)
                                {
                                    let chosen = if other == u1 && !level_contains_mvar(u2, id) {
                                        Some(u2)
                                    } else if other == u2 && !level_contains_mvar(u1, id) {
                                        Some(u1)
                                    } else {
                                        None
                                    };
                                    if let Some(chosen) = chosen {
                                        self.assign_level(id.clone(), chosen.clone())?;
                                        return Ok(true);
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        Ok(false)
    }

    /// Whether the pending equations are exactly those a previous non-final
    /// flush left deferred, with no assignment and no local-context change
    /// since. Each replay re-runs the joint batch and every individual retry,
    /// so without this a stuck equation is re-solved after every later
    /// constraint and drains the transaction's heartbeats.
    fn flush_is_stalled(&self) -> bool {
        let Some(stalled) = &self.stalled_flush else {
            return false;
        };
        stalled.equations.len() == self.equations.len()
            && &stalled.mvar_assignments == self.txn.mvars.assignments()
            && &stalled.universe_assignments == self.txn.universes.assignments()
            && stalled.lctx == self.txn.lctx
            && stalled
                .equations
                .iter()
                .zip(&self.equations)
                .all(|(seen, now)| seen.0 == now.sides && seen.1 == now.policy)
    }

    fn insert_implicits(
        &mut self,
        mut term: Typed,
        insertion: ImplicitInsertion<'_>,
    ) -> Result<Typed, NatDefinitionElabError> {
        loop {
            self.tick()?;
            let reduced = self.whnf(&term.type_)?;
            let ExprNode::ForallE {
                binder_type,
                body,
                binder_info,
                ..
            } = reduced.node()
            else {
                break;
            };
            let insert = match binder_info {
                BinderInfo::Default => false,
                BinderInfo::Implicit => !matches!(
                    insertion,
                    ImplicitInsertion::Expected(None) | ImplicitInsertion::InstanceQuery
                ),
                BinderInfo::InstImplicit => !matches!(insertion, ImplicitInsertion::Expected(None)),
                BinderInfo::StrictImplicit => {
                    matches!(insertion, ImplicitInsertion::ExplicitArgument)
                }
            };
            if !insert {
                // Field lookup consumes leading value defaults even when
                // its receiver was written with `@` (pin `consumeImplicits`).
                if matches!(insertion, ImplicitInsertion::FieldReceiver)
                    && let Some(argument) = optional::default_value(binder_type)
                {
                    let argument = argument.clone();
                    term.type_ = self.instantiate_codomain(body, &argument)?;
                    term.value = Expr::app(term.value, argument);
                    continue;
                }
                // A completed term keeps its named type. Unfolding a
                // function-backed monad here would store an anonymous Pi
                // in inferred action aliases, losing the constructor that
                // later Bind and MonadLiftT instance selection needs.
                // Argument and receiver consumers still need the exposed
                // telescope; conversion checks remain unchanged.
                if matches!(
                    insertion,
                    ImplicitInsertion::ExplicitArgument | ImplicitInsertion::FieldReceiver
                ) {
                    term.type_ = reduced;
                }
                break;
            }
            if let ImplicitInsertion::Expected(Some(expected)) = insertion {
                let expected = self.whnf(expected)?;
                if matches!(expected.node(), ExprNode::ForallE { binder_info: style, .. } if style == binder_info)
                {
                    break;
                }
            }
            let body = body.clone();
            let domain = binder_type.clone();
            let argument = if *binder_info == BinderInfo::InstImplicit {
                self.instance_hole(domain)?
            } else {
                let hole = self.hole(domain.clone())?;
                self.register_pending_synth_hole(&hole, &domain)?;
                hole
            };
            term.value = Expr::app(term.value, argument.clone());
            term.type_ = self.instantiate_codomain(&body, &argument)?;
        }
        Ok(term)
    }

    fn finish_term(
        &mut self,
        term: Typed,
        expected: Option<&Expr>,
    ) -> Result<Typed, NatDefinitionElabError> {
        let term = self.insert_implicits(term, ImplicitInsertion::Expected(expected))?;
        self.finish_explicit_term(term, expected)
    }

    fn finish_application(
        &mut self,
        term: Typed,
        expected: Option<&Expr>,
    ) -> Result<Typed, NatDefinitionElabError> {
        if self.has_optional_parameter(&term.type_)? {
            return self.finish_optional_application(term, expected);
        }
        self.finish_application_implicits(term, expected)
    }

    fn finish_application_implicits(
        &mut self,
        term: Typed,
        expected: Option<&Expr>,
    ) -> Result<Typed, NatDefinitionElabError> {
        // App.processImplicitArg/processInstImplicitArg continue after the
        // last written argument even without an expected result. Strict
        // implicits still require another argument; explicit `@` bypasses us.
        let insertion = expected.map_or(ImplicitInsertion::ApplicationEnd, |expected| {
            ImplicitInsertion::Expected(Some(expected))
        });
        let term = self.insert_implicits(term, insertion)?;
        self.finish_explicit_term(term, expected)
    }

    fn finish_explicit_term(
        &mut self,
        mut term: Typed,
        expected: Option<&Expr>,
    ) -> Result<Typed, NatDefinitionElabError> {
        // Resolve known dictionaries before their dependent result types enter
        // unification. Unknown class inputs still wait for the expected type.
        self.resolve_instances(false)?;
        if let Some(expected) = expected {
            // App.finalize propagates the expected type before ensureHasType
            // checks inferred type first (pin App.lean:651, TermElabM.lean:1310).
            // That order decides which of two holes remains an obligation.
            // A failed hint inserts no coercion and does not replace the check.
            // Between types without holes there is nothing it could tell.
            if matches!(term.value.node(), ExprNode::App { .. })
                && (has_holes(&self.instantiate(&term.type_)?)
                    || has_holes(&self.instantiate(expected)?))
            {
                self.coercion_eq(expected, &term.type_)?;
            }
            // The pin elaborates with first-order approximation on (`foApprox`): a result
            // `?m ?σ` that is no pattern meets `StateM Nat Nat` as `?m := StateM Nat`, `?σ := Nat`
            // (`processAssignmentFOApprox`), so `get`'s instance goal is known. The ordinary
            // unifier suspends such an equation; the hint publishes only a whole solution.
            if self.flexible_non_pattern(&term.type_)? {
                self.first_order_result_hint(&term.type_, expected)?;
            }
            term = self.coerce_expected(term, expected)?;
        }
        self.resolve_instances(false)?;
        term.value = self.lower_matrix_call(&term.value)?;
        term.value = self.lower_well_founded_call(&term.value)?;
        Ok(term)
    }

    /// The result of `type_` after consuming `count` remaining positional
    /// arguments (skipping intervening implicit/instance binders when
    /// `!explicit`, mirroring `getResultingTypeCore?`,
    /// `Lean/Elab/App.lean:449-505`), when it depends on none of them.
    pub(super) fn independent_result(
        &mut self,
        type_: &Expr,
        count: usize,
        explicit: bool,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        let mut remaining = count;
        let mut current = type_.clone();
        loop {
            self.tick()?;
            let reduced = if matches!(current.node(), ExprNode::ForallE { .. })
                || current.has_loose_bvars()
            {
                current.clone()
            } else {
                self.whnf(&current)?
            };
            if let ExprNode::ForallE {
                binder_type,
                body,
                binder_info,
                ..
            } = reduced.node()
            {
                if !explicit && *binder_info == BinderInfo::StrictImplicit && remaining == 0 {
                    break;
                }
                if !explicit && *binder_info != BinderInfo::Default {
                    current = body.clone();
                    continue;
                }
                if remaining > 0 {
                    remaining -= 1;
                    current = body.clone();
                    continue;
                }
                if !explicit
                    && (optional::default_value(binder_type).is_some()
                        || optional::is_auto_param(binder_type))
                {
                    current = body.clone();
                    continue;
                }
                if reduced.has_loose_bvars() {
                    return Ok(None);
                }
                if !explicit && self.has_optional_or_auto_parameter(&reduced)? {
                    return Ok(None);
                }
                break;
            }
            if remaining > 0 {
                return Ok(None);
            }
            break;
        }
        Ok((!current.has_loose_bvars()).then_some(current))
    }

    /// `Term.inferInstanceAs` (`Lean/Elab/BuiltinTerm.lean:371-399`):
    /// `inferInstanceAs T` and `inferInstanceAs <| T`.
    fn elaborate_infer_instance_as(
        &mut self,
        args: &[Syntax],
        expected: Option<&Expr>,
    ) -> Result<Typed, NatDefinitionElabError> {
        let type_syntax = match args {
            [keyword, type_syntax] => {
                expect_atom(keyword, "inferInstanceAs", "inferInstanceAs")?;
                type_syntax
            }
            [keyword, pipe, type_syntax] => {
                expect_atom(keyword, "inferInstanceAs", "inferInstanceAs")?;
                expect_atom(pipe, "<|", "inferInstanceAs")?;
                type_syntax
            }
            _ => return Err(failure(SourceInferenceError::Scope)),
        };
        let wrap = self.txn.options.get_bool(
            &Name::from_components(["backward", "inferInstanceAs", "wrap"]),
            true,
        );
        let expected_type = if wrap {
            let expected = expected.ok_or_else(|| failure(SourceInferenceError::ExpectedType))?;
            self.flush(false)?;
            self.resolve_instances(false)?;
            let expected = self.instantiate(expected)?;
            if expected.has_expr_mvar() {
                return Err(failure(SourceInferenceError::ExpectedType));
            }
            Some(expected)
        } else {
            None
        };
        let type_term = self.term(type_syntax, None)?;
        let _ = self.sort_level(&type_term)?;
        // Resolve already-determined instance-implicit arguments inside `type_syntax`
        // before unifying holes against `expected_type`, so `expected_type`'s own
        // instance choices do not poison `type_syntax` (`resynthInstImplicitArgs`,
        // `Lean/Elab/BuiltinTerm.lean:389`).
        self.flush(false)?;
        self.resolve_instances(false)?;
        if let Some(expected_type) = &expected_type {
            self.constrain_result_hint(&type_term.value, expected_type)?;
        }
        self.flush(false)?;
        self.resolve_instances(false)?;
        let type_ = self.instantiate(&type_term.value)?;
        let hole = self.instance_hole(type_.clone())?;
        self.resolve_instances(false)?;
        let value = self.instantiate(&hole)?;
        Ok(Typed { value, type_ })
    }

    /// Explicit application is a property of this syntactic head, not of a
    /// value or its binder types. It must not leak into argument elaboration.
    /// Whether `syntax` is a name alone, perhaps in parentheses or with universe levels, and
    /// not under `@`.
    fn is_bare_name(&mut self, syntax: &Syntax) -> Result<bool, NatDefinitionElabError> {
        let (head, explicit) = self.explicit_application_head(syntax)?;
        Ok(!explicit
            && (matches!(head, Syntax::Ident { .. })
                || head.kind() == Some(&parser_kind(&["Term", "explicitUniv"]))))
    }

    fn explicit_application_head<'a>(
        &mut self,
        mut syntax: &'a Syntax,
    ) -> Result<(&'a Syntax, bool), NatDefinitionElabError> {
        loop {
            self.tick()?;
            if let Some(inner) = parenthesized_inner(syntax)? {
                if overload::syntax_alternatives(inner).is_some() {
                    // App.elabAppFn tries a direct choice with all arguments,
                    // but its generic parenthesized head is elaborated first
                    // with no expected type. Preserve that ambiguity boundary.
                    return Ok((syntax, false));
                }
                syntax = inner;
                continue;
            }
            let kind = parser_kind(&["Term", "explicit"]);
            if syntax.kind() != Some(&kind) {
                return Ok((syntax, false));
            }
            let parts = expect_node(syntax, &kind, 2, "explicit application")?;
            expect_atom(&parts[0], "@", "explicit application prefix")?;
            let head = &parts[1];
            if self.lambda_syntax(head)?.is_some() {
                // `@fun` blocks a lambda's automatic prefix, but does not
                // make calls of that expression explicit applications.
                return Ok((syntax, false));
            }
            if !matches!(head, Syntax::Ident { .. })
                && head.kind() != Some(&parser_kind(&["Term", "explicitUniv"]))
                && head.kind() != Some(&parser_kind(&["Term", "proj"]))
            {
                return Err(failure(SourceInferenceError::ExpectedFunction));
            }
            return Ok((head, true));
        }
    }

    fn term(
        &mut self,
        syntax: &Syntax,
        expected: Option<Expr>,
    ) -> Result<Typed, NatDefinitionElabError> {
        self.root_term(syntax, expected, true)
    }

    /// A term a tactic elaborates as the pin's `refine no_implicit_lambda% t` (vendored
    /// `Lean/Elab/Tactic/Match.lean:58`, `Init/Tactics.lean:832`): `t` itself gets no implicit
    /// lambda (`Lean/Elab/BuiltinTerm.lean:208-209`), its subterms still do.
    fn term_without_implicit_lambda(
        &mut self,
        syntax: &Syntax,
        expected: Option<Expr>,
    ) -> Result<Typed, NatDefinitionElabError> {
        self.root_term(syntax, expected, false)
    }

    fn root_term(
        &mut self,
        syntax: &Syntax,
        expected: Option<Expr>,
        implicit_lambda: bool,
    ) -> Result<Typed, NatDefinitionElabError> {
        // An application whose argument the pin postpones and then refuses (`pattern_typing`,
        // R1 of franken_lean-z8j.1.6.3).
        self.begin_equation_macro_pass(syntax);
        self.check_preresolved_syntax(syntax)?;
        let observations = self.application_syntax.depth();
        let result = (|| {
            let check = expected
                .as_ref()
                .map(|expected| self.begin_application_typing(syntax, expected))
                .transpose()?
                .flatten();
            let original_addr = std::ptr::from_ref(syntax).addr();
            let syntax = self.lower_pattern_matrices(syntax)?;
            let saved_root_match = self.root_def_match_syntax;
            if saved_root_match == Some(original_addr) {
                self.root_def_match_syntax = Some(std::ptr::from_ref(syntax.as_ref()).addr());
            }
            if let Some(check) = &check {
                self.bind_application_typing(&syntax, check)?;
            }
            self.block_root_implicit_lambda = !implicit_lambda;
            let term = self.term_prepared(&syntax, expected);
            self.root_def_match_syntax = saved_root_match;
            let term = term?;
            if let Some(check) = check {
                self.finish_application_typing(&syntax, check)?;
            }
            Ok(term)
        })();
        self.application_syntax.truncate(observations);
        self.block_root_implicit_lambda = false;
        result
    }

    fn term_prepared(
        &mut self,
        syntax: &Syntax,
        expected: Option<Expr>,
    ) -> Result<Typed, NatDefinitionElabError> {
        self.term_prepared_with_field(syntax, expected, None, true)
    }

    /// Deferred field applications reenter the same worklist as ordinary
    /// applications, retaining named arguments, expected types and outParams.
    fn term_prepared_with_field<'a>(
        &mut self,
        syntax: &'a Syntax,
        expected: Option<Expr>,
        initial_field: Option<record_terms::FieldApplication<'a>>,
        finish: bool,
    ) -> Result<Typed, NatDefinitionElabError> {
        // Scoped term and tactic options are dynamically restored even when a
        // failed elaboration leaves its worklist before the closing frame.
        // Speculative retries restore their own complete Context checkpoints.
        let options = self.txn.options.clone();
        let pending_source_arguments = self.pending_source_arguments;
        let blocked = self.no_implicit_lambda_types.len();
        let macro_terms = self.tactic_macro_terms;
        let saved_calc_hole = self.calc_leading_hole.take();
        let saved_tactic_base = self.postponed_tactic_base_lctx;
        if self.postponed_tactic_base_lctx.is_none() {
            self.postponed_tactic_base_lctx = Some(self.txn.lctx.len());
        }
        let result = self.term_prepared_scoped(syntax, expected, None, initial_field, finish);
        self.txn.options = options;
        self.pending_source_arguments = pending_source_arguments;
        self.no_implicit_lambda_types.truncate(blocked);
        self.tactic_macro_terms = macro_terms;
        self.calc_leading_hole = saved_calc_hole;
        self.postponed_tactic_base_lctx = saved_tactic_base;
        result.and_then(TermResult::term)
    }

    fn run_decreasing_proof<'a>(
        &mut self,
        syntax: &'a Syntax,
        proof: tactics::ProofState<'a>,
    ) -> Result<Typed, NatDefinitionElabError> {
        let options = self.txn.options.clone();
        let pending_source_arguments = self.pending_source_arguments;
        let blocked = self.no_implicit_lambda_types.len();
        let macro_terms = self.tactic_macro_terms;
        self.tactic_macro_terms += 1;
        let result = self.term_prepared_scoped(syntax, None, Some(proof), None, true);
        self.txn.options = options;
        self.pending_source_arguments = pending_source_arguments;
        self.no_implicit_lambda_types.truncate(blocked);
        self.tactic_macro_terms = macro_terms;
        result.and_then(TermResult::term)
    }

    fn term_prepared_scoped<'a>(
        &mut self,
        syntax: &'a Syntax,
        expected: Option<Expr>,
        initial_proof: Option<tactics::ProofState<'a>>,
        initial_field: Option<record_terms::FieldApplication<'a>>,
        initial_finish: bool,
    ) -> Result<TermResult, NatDefinitionElabError> {
        let observations = self.application_syntax.depth();
        let saved_scope = self.source_scope.clone();
        let result = self.term_prepared_scoped_inner(
            syntax,
            expected,
            initial_proof,
            initial_field,
            initial_finish,
            true,
        );
        self.source_scope = saved_scope;
        // A failed proof alternative or suspended argument can abandon a
        // queued check. Its syntax identities expire with this worklist.
        self.application_syntax.truncate(observations);
        result
    }

    /// A generated root whose macro alternatives have already been exhausted.
    /// Descendants still use ordinary macro dispatch.
    fn term_prepared_expansion(
        &mut self,
        syntax: &Syntax,
        expected: Option<Expr>,
        finish: bool,
    ) -> Result<TermResult, NatDefinitionElabError> {
        let observations = self.application_syntax.depth();
        let saved_scope = self.source_scope.clone();
        let result = self.term_prepared_scoped_inner(syntax, expected, None, None, finish, false);
        self.source_scope = saved_scope;
        self.application_syntax.truncate(observations);
        result
    }

    fn term_prepared_scoped_inner<'a>(
        &mut self,
        syntax: &'a Syntax,
        expected: Option<Expr>,
        initial_proof: Option<tactics::ProofState<'a>>,
        initial_field: Option<record_terms::FieldApplication<'a>>,
        initial_finish: bool,
        expand_root: bool,
    ) -> Result<TermResult, NatDefinitionElabError> {
        use application::postponed;
        let without_implicit_lambda = std::mem::take(&mut self.block_root_implicit_lambda);
        /// An application's explicit arguments: a plain list (`Term.app`), or the elements of
        /// `⟨a, b, …⟩` interleaved with their `,` separators, which are skipped.
        #[derive(Clone, Copy)]
        enum Arguments<'a> {
            Plain(&'a [Syntax]),
            /// Arguments between separator atoms (`,` in `⟨a, b⟩`, `then`/`else` in `bif`).
            Separated(&'a [Syntax], &'static [&'static str]),
            /// Two explicit operands of an infix notation (`lhs op rhs`), in application order.
            Pair(&'a Syntax, &'a Syntax),
        }
        impl<'a> Arguments<'a> {
            fn split_first(self) -> Option<(&'a Syntax, Self)> {
                match self {
                    Arguments::Plain(items) => items
                        .split_first()
                        .map(|(first, rest)| (first, Arguments::Plain(rest))),
                    Arguments::Separated(items, separators) => {
                        let start = items.iter().position(|item| {
                            !matches!(item, Syntax::Atom { val, .. }
                                if separators.contains(&val.as_str()))
                        })?;
                        items[start..]
                            .split_first()
                            .map(|(first, rest)| (first, Arguments::Separated(rest, separators)))
                    }
                    Arguments::Pair(first, second) => {
                        Some((first, Arguments::Plain(std::slice::from_ref(second))))
                    }
                }
            }
            fn is_empty(self) -> bool {
                self.split_first().is_none()
            }
            fn len(self) -> usize {
                let (mut count, mut rest) = (0, self);
                while let Some((_, next)) = rest.split_first() {
                    count += 1;
                    rest = next;
                }
                count
            }
        }
        #[derive(Clone, Copy)]
        enum LetKind {
            Let,
            Have,
            LetI,
            HaveI,
            LetRec,
        }
        impl LetKind {
            fn opaque(self) -> bool {
                matches!(self, Self::Have | Self::HaveI | Self::LetRec)
            }
            fn inline(self) -> bool {
                matches!(self, Self::LetI | Self::HaveI)
            }
        }
        // Keep large continuations indirect. Every task otherwise inherits the
        // largest state's size, including temporaries in this evaluator's
        // native stack frame when an owned macro expansion reenters it.
        struct MatrixAbstraction {
            saved: LocalContext,
            params: Vec<(FVarId, Name, Expr, FVarId)>,
        }
        enum Task<'a> {
            RestoreOptions(KVMap),
            RestoreScope(OnWrite<SourceScope>, usize),
            RestoreMacroTerms(usize),
            EquationRhs,
            ApplicationTyping(&'a Syntax, pattern_typing::ApplicationCheck),
            DoJoinValue(Name, &'a Syntax, Option<Expr>),
            DoBindJoinStart(Name, &'a Syntax, &'a Syntax, Expr, bool),
            DoBindJoinBody(LocalContext, FVarId, Name, &'a Syntax, Expr),
            DoBindJoinValue(LocalContext, FVarId, Name, Typed),
            DoNestedAnnotation(&'a Syntax, Option<Expr>, bool),
            DoAction(&'a [Syntax], Option<Expr>),
            DoPureValue(Option<Expr>),
            DoBlockResult(Expr),
            CalcNext(calc::Build<'a>),
            CalcRelation(calc::Build<'a>, Option<(usize, Expr)>),
            CalcProof(calc::Build<'a>, Expr),
            /// A first calculation step without a proof: the term it starts from.
            CalcStart(calc::Build<'a>),
            /// A step's `by` block, elaborated once the chain has met the expected type.
            CalcDeferredVisit(MVarId, &'a Syntax),
            CalcDeferredAssign(MVarId),
            /// The finished chain, instantiated after its deferred step proofs.
            CalcDeferredFinish(Typed),
            MatrixScope(Vec<Name>),
            MatrixTypeCheck {
                subject: &'a Syntax,
                body: &'a Syntax,
                expected: Option<Expr>,
                finish: bool,
                hint_only: bool,
            },
            MatrixNamedEq {
                eq_name: Name,
                alias_name: Name,
                lhs: Typed,
                body: &'a Syntax,
                expected: Option<Expr>,
                finish: bool,
            },
            RestoreLocalFunctionRow(Option<Name>, Option<LocalContext>),
            CaptureRecursiveContext,
            MatchMotive(matching::MatchParts<'a>, Option<Expr>),
            MatchDiscriminant(matching::MatchParts<'a>, Option<Expr>, Option<Expr>),
            NomatchDiscriminant(Arguments<'a>, Vec<Typed>, Option<Expr>),
            MatchNext(Box<matching::MatchBuild<'a>>),
            MatchBranch(Box<matching::MatchBuild<'a>>, matching::BranchBinders),
            ConditionalNext(Box<matching::ConditionalBuild<'a>>),
            ConditionalBranch(Box<matching::ConditionalBuild<'a>>),
            Ascription(&'a Syntax, Option<Expr>, bool),
            AscribedValue(Expr, Option<Expr>, bool),
            /// `(e :)` (`elabTypeAscription`, empty type slot): insert ordinary
            /// trailing implicits on non-`@` terms, synthesize `e`'s own instance
            /// goals without postponing, restore outer pending goals, then ensure
            /// the outer expected type.
            EmptyAscription(&'a Syntax, Option<Expr>, Vec<MVarId>),
            Noindex,
            Borrowed,
            /// `↑e`'s value, made to have the expected type.
            Coerced(Option<Expr>),
            /// A field path, the syntax it is spelled at the end of, the arguments.
            Projection(Name, &'a Syntax, &'a [Syntax], Option<Expr>, bool, bool),
            RecordType(record_terms::RecordParts<'a>, Option<Expr>),
            RecordPrepare(record_terms::RecordParts<'a>, Option<Expr>, Vec<Typed>),
            RecordSource(record_terms::RecordParts<'a>, Option<Expr>, Vec<Typed>),
            EmptyBracesComplete(usize),
            RecordNext(Box<record_terms::RecordBuild<'a>>),
            RecordField(
                Box<record_terms::RecordBuild<'a>>,
                record_terms::RecordTarget,
            ),
            Visit(&'a Syntax, Option<Expr>, bool),
            /// Enter the term elaborators after macro dispatch, or where the
            /// pin resolves an application head without expanding its macros.
            Elaborate(&'a Syntax, Option<Expr>, bool),
            /// `no_implicit_lambda% e`: `e`, its expected type marked for as long as it is visited.
            VisitWithoutImplicitLambda(&'a Syntax, Option<Expr>, bool),
            RestoreImplicitLambda(usize),
            Observe(&'a Syntax, LocalContext),
            RecordParentheses(&'a Syntax),
            Function(&'a [Syntax], Option<Expr>, bool),
            StartApplication(&'a Syntax, &'a Syntax, &'a [Syntax], Option<Expr>, bool),
            NamedNext(application::NamedApplication<'a>),
            NamedArgument(application::NamedApplication<'a>, Expr),
            CheckArgument(&'a Syntax, Expr, bool),
            InferredExceptionArgument(Expr),
            ArgumentComplete(usize),
            ForCollection(Option<Expr>),
            Argument(Typed, Expr, Arguments<'a>, Option<Expr>, bool),
            Apply(Typed, Arguments<'a>, Option<Expr>, bool),
            ApplyNext(Typed, Arguments<'a>, Option<Expr>, bool),
            Infix(BoundedInfixIntrinsic, Option<Expr>),
            Operator(operators::OperatorTree<'a>, Option<Expr>, Vec<bool>),
            /// An operator's result and the holes of its postponed leaves, whose values are
            /// the last ones visited.
            PostponedLeaves(Typed, Vec<Expr>),
            /// A `let`'s value that waited for the body to fix its type, and the holes that stand
            /// for it and for that type ([`Context::let_match_waits`]).
            LetMatch(&'a Syntax, Expr, Expr),
            Arrow(Option<Expr>),
            BinderNext(binders::Telescope<'a>),
            BinderDomain(binders::Telescope<'a>),
            BinderBody(binders::Telescope<'a>),
            LocalFunctionPrepared(Box<local_functions::Build<'a>>),
            LocalFunctionAnnotation(Box<local_functions::Build<'a>>),
            LocalFunctionCheck(Box<local_functions::Build<'a>>),
            LocalFunctionStart(Box<local_functions::Build<'a>>, Option<usize>),
            LocalFunctionValue(Box<local_functions::Build<'a>>, usize),
            LocalInferenceContinuation(Box<local_functions::inference::Replay<'a>>),
            LocalInferenceFinish(Box<local_functions::inference::Replay<'a>>, Typed, usize),
            LocalRecInferenceReplay(Box<local_functions::RecursiveReplay<'a>>),
            LocalRecInferenceFinish(MVarId, Expr, Typed, LocalContext),
            LocalCourseOriginal(
                Box<local_functions::Build<'a>>,
                Box<recursion::OriginalBody>,
                usize,
            ),
            LocalCourseValue(Box<recursion::CourseBuild>, Typed, usize),
            LetAnnotation(Name, &'a Syntax, &'a Syntax, Option<Expr>, LetKind),
            LetValue(Name, Option<Expr>, &'a Syntax, Option<Expr>, LetKind),
            LetBody(LocalContext, FVarId, Name, Typed, LetKind),
            MatrixAbstraction(Box<MatrixAbstraction>),
            PrivateDecl(Box<tactics::PrivateDeclState>),
            RewriteTerm(
                tactics::ProofState<'a>,
                tactics::ProofGoal,
                bool,
                tactics::RewriteOccs,
                std::collections::VecDeque<tactics::RewriteRule<'a>>,
                bool,
                usize,
            ),
            Proof(tactics::ProofState<'a>),
            ProofAdvanced(tactics::ProofState<'a>, Box<tactics::ProofAction<'a>>),
            AuxiliaryProof(tactics::ProofState<'a>, tactics::ProofGoal),
            ChangeTarget(
                tactics::ProofState<'a>,
                tactics::ProofGoal,
                Option<tactics::RewriteLocations>,
            ),
            SimpaTerm(
                tactics::ProofState<'a>,
                tactics::ProofGoal,
                &'a [Syntax],
                usize,
                Option<usize>,
                usize,
                Option<usize>,
            ),
            ProofEliminate(
                tactics::ProofState<'a>,
                tactics::ProofGoal,
                &'a [Syntax],
                bool,
                Vec<Option<Name>>,
                usize,
            ),
            ProofCases(
                tactics::ProofState<'a>,
                tactics::ProofGoal,
                Name,
                Option<(&'a Syntax, &'a Syntax)>,
            ),
            ProofGeneralize(
                tactics::ProofState<'a>,
                tactics::ProofGoal,
                Vec<(Name, Option<Name>)>,
                Vec<FVarId>,
                usize,
            ),
            ProofBindingType(
                tactics::ProofState<'a>,
                tactics::ProofGoal,
                tactics::LocalBinding,
                &'a Syntax,
            ),
            ProofBindingValue(
                tactics::ProofState<'a>,
                tactics::ProofGoal,
                tactics::LocalBinding,
                Option<Expr>,
                usize,
                Option<usize>,
            ),
            ProofSpecialize(tactics::ProofState<'a>, tactics::ProofGoal),
            ProofTerm(
                tactics::ProofState<'a>,
                tactics::ProofGoal,
                Option<usize>,
                Option<usize>,
                Option<usize>,
            ),
            MatchTerm(
                tactics::ProofState<'a>,
                tactics::ProofGoal,
                Option<matching::SourceBranchTyping>,
                usize,
                Option<usize>,
            ),
            RefineTerm(
                tactics::ProofState<'a>,
                tactics::ProofGoal,
                usize,
                Option<usize>,
            ),
        }
        let mut values: Vec<Typed> = Vec::new();
        let mut tasks = vec![if let Some(field) = initial_field {
            values.push(field.receiver);
            Task::Projection(
                field.path,
                syntax,
                field.arguments,
                expected,
                field.explicit,
                field.finish,
            )
        } else {
            match initial_proof {
                Some(proof) => Task::Proof(proof),
                None if without_implicit_lambda => {
                    Task::VisitWithoutImplicitLambda(syntax, expected, expand_root)
                }
                None if expand_root => Task::Visit(syntax, expected, initial_finish),
                None => Task::Elaborate(syntax, expected, initial_finish),
            }
        }];
        enum Attempt<'a> {
            Proof(
                Box<tactics::backtrack::Checkpoint<'a>>,
                postponed::Queue<'a>,
            ),
            LocalFunction(Box<local_functions::Checkpoint<'a>>, postponed::Queue<'a>),
            LocalInference(
                Box<local_functions::inference::Checkpoint<'a>>,
                postponed::Queue<'a>,
            ),
            LocalReplay(
                Box<local_functions::inference::ReplayCheckpoint>,
                postponed::Queue<'a>,
            ),
            Argument(Box<postponed::Checkpoint<'a>>),
            EmptyBraces(Box<record_terms::EmptyBraces>, postponed::Queue<'a>),
        }
        fn local_inference_owns(
            context: &mut Context,
            attempts: &[Attempt<'_>],
            blocker: Option<&MVarId>,
        ) -> Result<bool, NatDefinitionElabError> {
            let Some(blocker) = blocker else {
                return Ok(false);
            };
            for attempt in attempts.iter().rev() {
                context.tick()?;
                if let Attempt::LocalInference(checkpoint, _) = attempt
                    && checkpoint.owns(context, blocker)?
                {
                    return Ok(true);
                }
            }
            Ok(false)
        }
        // Without a checkpoint that can replay this receiver, constructor
        // patterns may still constrain its closed scope hole normally.
        fn match_receiver_is_owned(
            context: &mut Context,
            attempts: &[Attempt<'_>],
            blocker: &MVarId,
        ) -> Result<bool, NatDefinitionElabError> {
            let blockers = [postponed::Blocker {
                id: blocker.clone(),
                problem: failure(SourceInferenceError::Match(
                    matching::MatchError::ExpectedInductive,
                )),
            }];
            for attempt in attempts.iter().rev() {
                context.tick()?;
                let owned = match attempt {
                    Attempt::LocalInference(checkpoint, _) => checkpoint.owns(context, blocker)?,
                    Attempt::Argument(checkpoint) => {
                        checkpoint.owned_blocker(context, &blockers)?.is_some()
                    }
                    _ => false,
                };
                if owned {
                    return Ok(true);
                }
            }
            Ok(false)
        }
        // A generated descendant or an overload trial can reenter this
        // evaluator. Return from the large native task dispatcher first.
        // The queues and checkpoints keep its continuations on the heap.
        enum Step<'a> {
            Complete(TermResult),
            SyntaxChoice {
                alternatives: &'a [Syntax],
                arguments: Option<&'a [Syntax]>,
                expected: Option<Expr>,
                explicit: bool,
            },
            ExpandTerm {
                syntax: &'a Syntax,
                expected: Option<Expr>,
                finish: bool,
                locals: Option<LocalContext>,
            },
            // Binding parameter types can reenter term elaboration. Unwind
            // the task dispatcher first, then resume the same visit.
            StartLocalFunction(local_functions::Binding<'a>, Option<Expr>),
            // Both operands of h ▸ e can reenter term elaboration, including
            // another substitution. Keep only the outer continuation live.
            Substitute {
                args: &'a [Syntax],
                expected: Option<Expr>,
                finish: bool,
            },
            // Eliminator motives and minor premises can themselves contain
            // eliminators, including those selected by field notation.
            Eliminator {
                function: Typed,
                arguments: &'a [Syntax],
                info: eliminator::ElimInfo,
                expected: Option<Expr>,
            },
            NamedEliminator(application::NamedApplication<'a>),
            // Rewritten matches and nested constructors own their syntax.
            // It cannot be borrowed by a Visit on the caller's worklist.
            Rewritten {
                syntax: Syntax,
                expected: Option<Expr>,
                finish: bool,
            },
            AdvanceProof(tactics::ProofState<'a>),
        }
        #[inline(never)]
        fn run_native_tasks<T>(run: impl FnOnce() -> T) -> T {
            run()
        }
        let mut attempts: Vec<Attempt<'_>> = Vec::new();
        let inherited_pending_arguments = self.pending_source_arguments;
        let mut pending = postponed::Queue::default();
        let mut tactic_result = None;
        loop {
            let mut blocked_application = None;
            let mut containing_argument = None;
            let mut containing_local_replay = None;
            let mut blocked_initial_application = None;
            let mut escaping_owned_blocker = None;
            let mut resume = None;
            let result = loop {
                let step = run_native_tasks(|| {
                    loop {
                        let resumed = resume.is_some();
                        let task = if let Some(task) = resume.take() {
                            // The suspended task already selected pending work,
                            // consumed its tick and closed any scope. Finish it
                            // before another argument or default can interleave.
                            task
                        } else {
                            self.pending_source_arguments =
                                inherited_pending_arguments || !pending.is_empty();
                            let closes_scope = matches!(
                                tasks.last(),
                                Some(
                                    Task::BinderBody(..)
                                        | Task::LetBody(..)
                                        | Task::MatrixAbstraction(..)
                                        | Task::PrivateDecl(..)
                                        | Task::LocalFunctionValue(..)
                                        | Task::LocalInferenceFinish(..)
                                        | Task::LocalCourseOriginal(..)
                                        | Task::LocalCourseValue(..)
                                        | Task::MatchBranch(..)
                                        | Task::DoBindJoinBody(..)
                                        | Task::DoBindJoinValue(..)
                                        | Task::ProofTerm(..)
                                        | Task::AuxiliaryProof(..)
                                        | Task::MatchTerm(..)
                                        | Task::RefineTerm(..)
                                        | Task::ApplicationTyping(..)
                                        | Task::EquationRhs
                                )
                            ) || matches!(tasks.last(), Some(Task::ConditionalBranch(state))
                        if state.closes_scope());
                            let mut ready = pending.take_ready(self)?;
                            if ready.is_none()
                                && (tasks.is_empty() || closes_scope)
                                && pending.has_current_scope(self)?
                            {
                                // A let/lambda closes before the overall term worklist
                                // is empty. Finish inference while captured locals are
                                // still available, resuming between individual defaults
                                // so the callback can constrain other pending numerals.
                                self.resolve_instances(false)?;
                                self.flush(false)?;
                                ready = pending.take_ready(self)?;
                                if ready.is_none() {
                                    // A call like `loop xs ⟨seed⟩` can need the body
                                    // to infer an argument type. Replay before defaulting
                                    // or closing the let, keeping any intervening plain
                                    // lets (such as `let seed := n`) in their original
                                    // order. Never cross another computation or binder.
                                    let mut outer = tasks.as_slice();
                                    while let [rest @ .., Task::LetBody(.., LetKind::Let)] = outer {
                                        self.tick()?;
                                        outer = rest;
                                    }
                                    if matches!(
                                        outer,
                                        [
                                            ..,
                                            Task::LocalRecInferenceReplay(_),
                                            Task::LetBody(.., LetKind::LetRec)
                                        ]
                                    ) {
                                        let replay = outer.len() - 2;
                                        tasks[replay..].rotate_left(1);
                                        continue;
                                    }
                                    let blockers = pending.scope_blockers(self)?;
                                    if !blockers.is_empty() {
                                        for (index, attempt) in attempts.iter().enumerate().rev() {
                                            self.tick()?;
                                            if let Attempt::Argument(checkpoint) = attempt
                                                && let Some(blocker) =
                                                    checkpoint.outer_blocker(self, &blockers)?
                                            {
                                                // Rewind the whole containing argument,
                                                // not an already-closed inner lambda.
                                                // The blocker belongs to that snapshot.
                                                blocked_application = Some(blocker.id);
                                                containing_argument = Some(index);
                                                return Err(blocker.problem);
                                            }
                                        }
                                    }
                                    if self.resolve_next_default_instance()? {
                                        continue;
                                    }
                                    if let Some(blocker) = blockers.into_iter().next() {
                                        if self.tactic_macro_depth != 0 {
                                            // This queue borrows an owned generated tree.
                                            // Its containing source argument must replay it
                                            // before a closing scope discards that tree.
                                            escaping_owned_blocker = Some(blocker.clone());
                                            return Err(blocker.problem);
                                        }
                                        if self.allow_binder_postpone && attempts.is_empty() {
                                            self.binder_suspension = Some(blocker.id);
                                            return Err(blocker.problem);
                                        }
                                    }
                                }
                            }
                            if let Some(argument) = ready {
                                let checkpoint = postponed::Checkpoint::resume(
                                    self,
                                    &pending,
                                    argument,
                                    tasks.len(),
                                    values.len(),
                                );
                                let syntax = checkpoint.syntax;
                                let expected = checkpoint.expected.clone();
                                checkpoint.enter_options(self);
                                let index = attempts.len();
                                attempts.push(Attempt::Argument(Box::new(checkpoint)));
                                tasks.push(Task::ArgumentComplete(index));
                                tasks.push(Task::Visit(syntax, Some(expected), true));
                            }
                            let Some(task) = tasks.pop() else {
                                pending.finish(self)?;
                                break;
                            };
                            self.tick()?;
                            if matches!(
                                &task,
                                Task::BinderBody(..)
                                    | Task::LetBody(..)
                                    | Task::MatrixAbstraction(..)
                                    | Task::PrivateDecl(..)
                                    | Task::LocalFunctionValue(..)
                                    | Task::LocalInferenceFinish(..)
                                    | Task::LocalCourseOriginal(..)
                                    | Task::LocalCourseValue(..)
                                    | Task::MatchBranch(..)
                                    | Task::DoBindJoinBody(..)
                                    | Task::DoBindJoinValue(..)
                                    | Task::ProofTerm(..)
                                    | Task::MatchTerm(..)
                                    | Task::RefineTerm(..)
                                    | Task::ApplicationTyping(..)
                                    | Task::EquationRhs
                            ) || matches!(&task, Task::ConditionalBranch(state) if state.closes_scope())
                            {
                                // Every still-unresolved argument keeps its original
                                // scope. A later assignment cannot enter a lambda or
                                // structural branch after that scope has been closed.
                                pending.close_scope(self)?;
                            }
                            task
                        };
                        let expand_macro = matches!(&task, Task::Visit(..));
                        // Visiting a term enters a fresh macro scope. Elaborating
                        // its expanded form or an already resolved head does not.
                        if expand_macro && let Some(header) = &mut self.header_hygiene {
                            header.fresh()?;
                        }
                        match task {
                            Task::EquationRhs => self.finish_equation_rhs()?,
                            Task::RestoreOptions(options) => self.txn.options = options,
                            Task::RestoreScope(saved_scope, instance_start) => {
                                let result =
                                    self.resolve_instances_from(instance_start, true, false);
                                self.source_scope = saved_scope;
                                result?;
                            }
                            Task::ApplicationTyping(syntax, check) => {
                                self.finish_application_typing(syntax, check)?;
                            }
                            Task::DoPureValue(expected) => {
                                let argument = values.pop().expect("do return value visit");
                                let monad = match &expected {
                                    Some(type_) => self.do_monad(type_)?,
                                    None => None,
                                };
                                let function = self.do_operation(false, monad)?;
                                let function = self.do_pure_result(function, expected.as_ref())?;
                                let function = self.insert_implicits(
                                    function,
                                    ImplicitInsertion::ExplicitArgument,
                                )?;
                                let term = self.match_apply(function, argument)?;
                                values.push(self.finish_application(term, expected.as_ref())?);
                            }
                            Task::DoBlockResult(expected) => {
                                let mut term = values.pop().expect("do block body visit");
                                self.constrain_type(&term.type_, &expected)?;
                                term.type_ = expected;
                                values.push(term);
                            }
                            Task::CheckArgument(syntax, expected, infer_exception_action) => {
                                if let Some(checkpoint) = postponed::Checkpoint::argument(
                                    self,
                                    &pending,
                                    syntax,
                                    expected.clone(),
                                    tasks.len(),
                                    values.len(),
                                )? {
                                    let index = attempts.len();
                                    attempts.push(Attempt::Argument(Box::new(checkpoint)));
                                    tasks.push(Task::ArgumentComplete(index));
                                }
                                if infer_exception_action {
                                    tasks.push(Task::InferredExceptionArgument(expected));
                                    tasks.push(Task::Visit(syntax, None, true));
                                } else {
                                    tasks.push(Task::Visit(syntax, Some(expected), true));
                                }
                            }
                            Task::InferredExceptionArgument(expected) => {
                                let action = values.pop().expect("inferred protected action visit");
                                values.push(self.finish_do_exception_action(action, &expected)?);
                            }
                            Task::ArgumentComplete(index) => {
                                if index + 1 != attempts.len() {
                                    return Err(failure(SourceInferenceError::Scope));
                                }
                                let Some(Attempt::Argument(checkpoint)) = attempts.last() else {
                                    return Err(failure(SourceInferenceError::Scope));
                                };
                                if checkpoint.tasks != tasks.len()
                                    || checkpoint.values + 1 != values.len()
                                {
                                    return Err(failure(SourceInferenceError::Scope));
                                }
                                if let Some(hole) = &checkpoint.hole {
                                    let value = values.pop().expect("resumed argument visit");
                                    self.constrain_type(&value.type_, &checkpoint.expected)?;
                                    self.flush(false)?;
                                    let ExprNode::MVar { id } = hole.node() else {
                                        return Err(failure(SourceInferenceError::Scope));
                                    };
                                    self.txn
                                        .assign_mvar(
                                            id.clone(),
                                            value.value,
                                            AssignmentJustification::SyntheticHole,
                                        )
                                        .map_err(|error| {
                                            failure(SourceInferenceError::Unification(Box::new(
                                                UnificationError::Metavariable(error),
                                            )))
                                        })?;
                                }
                                checkpoint.finish_options(self);
                                attempts.pop();
                            }
                            Task::DoAction(arguments, expected) => {
                                let action = values.pop().expect("do action visit");
                                let function = self.do_action(action)?;
                                tasks.push(Task::Apply(
                                    function,
                                    Arguments::Plain(arguments),
                                    expected,
                                    false,
                                ));
                            }
                            Task::CalcNext(mut build) => {
                                if let Some(&(relation, proof)) = build.steps.get(build.cursor) {
                                    if proof.is_none() {
                                        tasks.push(Task::CalcStart(build));
                                        tasks.push(Task::Visit(relation, None, true));
                                        continue;
                                    }
                                    // The pin elaborates a calc relation with
                                    // `elabType`; its result may inhabit any Sort.
                                    let expected = self.type_expected()?;
                                    let prev_calc_hole = self.calc_leading_hole.take();
                                    if let Some(hole_addr) = calc::leading_hole_addr(relation)
                                        && let Some(prev_ty) =
                                            self.calculation_previous_rhs_type(&build)?
                                    {
                                        self.calc_leading_hole = Some((hole_addr, prev_ty));
                                    }
                                    tasks.push(Task::CalcRelation(build, prev_calc_hole));
                                    tasks.push(Task::Visit(relation, Some(expected), true));
                                } else {
                                    let deferred = std::mem::take(&mut build.deferred);
                                    let chain = self.finish_calculation(build)?;
                                    if deferred.is_empty() {
                                        values.push(chain);
                                    } else {
                                        tasks.push(Task::CalcDeferredFinish(chain));
                                        for (hole, proof) in deferred.into_iter().rev() {
                                            tasks.push(Task::CalcDeferredVisit(hole, proof));
                                        }
                                    }
                                }
                            }
                            Task::CalcDeferredVisit(hole, proof) => {
                                let expected = self.deferred_calculation_type(&hole)?;
                                tasks.push(Task::CalcDeferredAssign(hole));
                                tasks.push(Task::Visit(proof, Some(expected), true));
                            }
                            Task::CalcDeferredAssign(hole) => {
                                let proof = values.pop().expect("deferred calculation proof visit");
                                self.assign_calculation_proof(hole, proof)?;
                            }
                            Task::CalcDeferredFinish(mut chain) => {
                                chain.value = self.instantiate(&chain.value)?;
                                chain.type_ = self.instantiate(&chain.type_)?;
                                values.push(chain);
                            }
                            Task::CalcStart(mut build) => {
                                let start = values.pop().expect("calculation start visit");
                                let (relation, proof) = self.calculation_start(start)?;
                                let relation =
                                    self.prepare_calculation_step(&mut build, relation)?;
                                self.add_calculation_step(&mut build, relation, proof)?;
                                tasks.push(Task::CalcNext(build));
                            }
                            Task::CalcRelation(mut build, prev_calc_hole) => {
                                self.calc_leading_hole = prev_calc_hole;
                                let relation = values.pop().expect("calculation relation visit");
                                let relation =
                                    self.prepare_calculation_step(&mut build, relation)?;
                                let proof = build.steps[build.cursor]
                                    .1
                                    .ok_or_else(|| failure(SourceInferenceError::Scope))?;
                                if self.deferred_calculation_proof(&relation, proof)? {
                                    self.defer_calculation_proof(&mut build, relation, proof)?;
                                    tasks.push(Task::CalcNext(build));
                                    continue;
                                }
                                tasks.push(Task::CalcProof(build, relation.clone()));
                                tasks.push(Task::Visit(proof, Some(relation), true));
                            }
                            Task::CalcProof(mut build, relation) => {
                                let proof = values.pop().expect("calculation step proof visit");
                                self.add_calculation_step(&mut build, relation, proof)?;
                                tasks.push(Task::CalcNext(build));
                            }
                            Task::MatrixScope(rows) => {
                                for row in rows {
                                    self.tick()?;
                                    if !self.matrix_rows.remove(&row) {
                                        return Err(failure(SourceInferenceError::Match(
                                            matching::MatchError::UnreachableRow,
                                        )));
                                    }
                                }
                            }
                            Task::MatrixNamedEq {
                                eq_name,
                                alias_name,
                                lhs,
                                body,
                                expected,
                                finish,
                            } => {
                                let rhs = values.pop().expect("named pattern equality rhs");
                                self.constrain(&lhs.value, &rhs.value)?;
                                self.flush(false)?;
                                let lhs_type = self.instantiate(&lhs.type_)?;
                                let lhs_val = self.instantiate(&lhs.value)?;
                                let rhs_val = self.instantiate(&rhs.value)?;
                                let level = self.sort_level_of(&lhs_type)?;
                                // Inside the alternative, x is an independent
                                // binder. Only h witnesses x = p. Substitute the
                                // checked receiver when closing the branch so
                                // the reflexivity proof has exactly that type.
                                let outer = self.txn.lctx.clone();
                                let alias = FVarId(self.fresh_name()?);
                                self.txn.lctx.add_param(
                                    alias.clone(),
                                    alias_name.clone(),
                                    lhs_type.clone(),
                                    BinderInfo::Default,
                                );
                                self.pattern_equality_aliases.insert(alias.clone());
                                self.opaque_locals.insert(alias.clone());
                                tasks.push(Task::LetBody(
                                    outer,
                                    alias.clone(),
                                    alias_name,
                                    lhs,
                                    LetKind::HaveI,
                                ));
                                let eq_type = Expr::app(
                                    Expr::app(
                                        Expr::app(
                                            Expr::const_(
                                                Name::from_components(["Eq"]),
                                                vec![level.clone()],
                                            ),
                                            lhs_type.clone(),
                                        ),
                                        Expr::fvar(alias),
                                    ),
                                    rhs_val,
                                );
                                let eq_proof = Expr::app(
                                    Expr::app(
                                        Expr::const_(
                                            Name::from_components(["Eq", "refl"]),
                                            vec![level],
                                        ),
                                        lhs_type,
                                    ),
                                    lhs_val,
                                );
                                let saved = self.txn.lctx.clone();
                                let id = FVarId(self.fresh_name()?);
                                self.txn.lctx.add_param(
                                    id.clone(),
                                    eq_name.clone(),
                                    eq_type.clone(),
                                    BinderInfo::Default,
                                );
                                self.opaque_locals.insert(id.clone());
                                tasks.push(Task::LetBody(
                                    saved,
                                    id,
                                    eq_name,
                                    Typed {
                                        value: eq_proof,
                                        type_: eq_type,
                                    },
                                    LetKind::Have,
                                ));
                                tasks.push(Task::Visit(body, expected, finish));
                            }
                            Task::MatrixTypeCheck {
                                subject,
                                body,
                                expected,
                                finish,
                                hint_only,
                            } => {
                                let annotation =
                                    values.pop().expect("pattern type annotation visit");
                                self.sort_level(&annotation)?;
                                let value = self.atom(subject, None)?;
                                let subject_type = self.instantiate(&value.type_)?;
                                let target_type = self.instantiate(&annotation.value)?;
                                if hint_only {
                                    let subject_whnf = self.whnf(&subject_type)?;
                                    if matches!(subject_whnf.node(), ExprNode::MVar { .. }) {
                                        if let Some(subject_sort) =
                                            self.known_type(&subject_whnf)?
                                        {
                                            self.constrain_type(&subject_sort, &annotation.type_)?;
                                        }
                                        self.constrain_type(&subject_whnf, &target_type)?;
                                    }
                                } else {
                                    self.constrain_type(&subject_type, &target_type)?;
                                    let subject_type = self.instantiate(&subject_type)?;
                                    let target_type = self.instantiate(&target_type)?;
                                    if subject_type != target_type
                                        && let ExprNode::FVar { id: subject_id } =
                                            value.value.node()
                                    {
                                        let aliases: Vec<(FVarId, Name)> = self
                                            .txn
                                            .lctx
                                            .decls()
                                            .iter()
                                            .filter(|decl| {
                                                self.matrix_aliases.get(&decl.id).is_some_and(
                                                    |expr| {
                                                        matches!(
                                                            expr.node(),
                                                            ExprNode::FVar { id }
                                                                if id == subject_id
                                                        )
                                                    },
                                                )
                                            })
                                            .map(|decl| (decl.id.clone(), decl.user_name.clone()))
                                            .collect();
                                        for (old_id, alias_name) in aliases {
                                            let saved = self.txn.lctx.clone();
                                            let new_id = FVarId(self.fresh_name()?);
                                            let typed_value = Typed {
                                                value: value.value.clone(),
                                                type_: target_type.clone(),
                                            };
                                            self.txn.lctx.add_let(
                                                new_id.clone(),
                                                alias_name.clone(),
                                                target_type.clone(),
                                                value.value.clone(),
                                            );
                                            self.matrix_aliases
                                                .insert(new_id.clone(), value.value.clone());
                                            if self.pattern_equality_aliases.contains(&old_id) {
                                                self.pattern_equality_aliases
                                                    .insert(new_id.clone());
                                            }
                                            if self.trace_pattern_aliases.contains(&old_id) {
                                                self.trace_pattern_aliases.insert(new_id.clone());
                                            }
                                            tasks.push(Task::LetBody(
                                                saved,
                                                new_id,
                                                alias_name,
                                                typed_value,
                                                LetKind::Let,
                                            ));
                                        }
                                    }
                                }
                                tasks.push(Task::Visit(body, expected, finish));
                            }
                            Task::RestoreLocalFunctionRow(row, locals) => {
                                self.local_function_lifting.active_matrix_row = row;
                                if let Some(locals) = locals {
                                    self.txn.lctx = locals;
                                }
                            }
                            Task::Observe(syntax, locals) => {
                                let term = values.last().expect("observed term visit");
                                self.observe_term(syntax, term.clone(), locals)?;
                            }
                            Task::RecordParentheses(syntax) => {
                                let term = values.last().expect("parenthesized term visit");
                                if let ExprNode::Const { name, .. } = term.value.node() {
                                    self.record_constant_use(syntax, name)?;
                                }
                            }
                            Task::CaptureRecursiveContext => {
                                let value = values.pop().expect("contextual match visit");
                                values.push(self.capture_recursive_context(value)?);
                            }
                            Task::VisitWithoutImplicitLambda(syntax, expected, expand_macro) => {
                                tasks.push(Task::RestoreImplicitLambda(
                                    self.no_implicit_lambda_types.len(),
                                ));
                                if let Some(type_) = &expected {
                                    let type_ = self.instantiate(type_)?;
                                    self.no_implicit_lambda_types.push(type_);
                                }
                                tasks.push(if expand_macro {
                                    Task::Visit(syntax, expected, true)
                                } else {
                                    Task::Elaborate(syntax, expected, true)
                                });
                            }
                            Task::RestoreImplicitLambda(length) => {
                                self.no_implicit_lambda_types.truncate(length);
                            }
                            Task::RestoreMacroTerms(previous) => {
                                self.tactic_macro_terms = previous;
                            }
                            Task::Visit(syntax, expected, finish)
                            | Task::Elaborate(syntax, expected, finish) => {
                                if !resumed
                                    && let Some((row, body)) =
                                        equation_theorems::macro_replay::parts(syntax)
                                {
                                    if self.begin_equation_rhs(row, body, finish)? {
                                        tasks.push(Task::EquationRhs);
                                    }
                                    tasks.push(if expand_macro {
                                        Task::Visit(body, expected, finish)
                                    } else {
                                        Task::Elaborate(body, expected, finish)
                                    });
                                    continue;
                                }
                                if expand_macro {
                                    let locals =
                                        self.observes_term(syntax).then(|| self.txn.lctx.clone());
                                    if let Some(columns) = patterns::prepared_empty_matrix(syntax)?
                                    {
                                        let terms = columns
                                            .iter()
                                            .map(|column| self.atom(column, None))
                                            .collect::<Result<Vec<_>, _>>()?;
                                        if let Some(locals) = locals {
                                            tasks.push(Task::Observe(syntax, locals));
                                        }
                                        tasks.push(Task::Proof(
                                            self.start_empty_match(terms, expected)?,
                                        ));
                                        continue;
                                    }
                                    if let Some(literal) =
                                        tactics::imported_macros::prepared_pattern_literal(syntax)?
                                    {
                                        // The matrix already expanded and decoded this literal.
                                        // Elaborate its primitive syntax in this worklist: a
                                        // nested evaluator retains another large native frame.
                                        // Only num/str/char cross this boundary; their atom
                                        // elaborators never visit child syntax. Skipping this
                                        // lookup preserves compact predecessors without
                                        // disabling macros for deferred sibling arguments.
                                        if let Some(locals) = locals {
                                            tasks.push(Task::Observe(syntax, locals));
                                        }
                                        tasks.push(Task::Elaborate(literal, expected, finish));
                                        continue;
                                    }
                                    if let Some(test) = self.numeral_pattern_test(syntax)? {
                                        if let Some(locals) = locals {
                                            tasks.push(Task::Observe(syntax, locals));
                                        }
                                        tasks.push(Task::Visit(test, expected, finish));
                                        continue;
                                    }
                                    return Ok(Step::ExpandTerm {
                                        syntax,
                                        expected,
                                        finish,
                                        locals,
                                    });
                                }
                                // The pin's implicit lambda (`binders::start_implicit_lambda`). The
                                // body is this same term against the type that remains.
                                // elabImplicitLambdaAux enters elabUsingElabFns directly:
                                // an unsupported macro must not execute a second time.
                                if finish
                                    && let Some(type_) = &expected
                                    && let Some(state) =
                                        self.start_implicit_lambda(syntax, type_)?
                                {
                                    let expected = self.telescope_body_expected(&state)?;
                                    tasks.push(Task::BinderBody(state));
                                    tasks.push(Task::Elaborate(syntax, expected, true));
                                    continue;
                                }
                                self.observe_completion(syntax)?;
                                if self.observes_term(syntax) {
                                    tasks.push(Task::Observe(syntax, self.txn.lctx.clone()));
                                }
                                if let Some(inner) = parenthesized_inner(syntax)? {
                                    // The builtin expandParen macro gets its own scope
                                    // even when it returns the inner syntax unchanged.
                                    self.header_scope()?;
                                    if self.references.is_some() {
                                        tasks.push(Task::RecordParentheses(syntax));
                                    }
                                    tasks.push(Task::Visit(inner, expected, finish));
                                    continue;
                                }
                                if syntax.kind() == Some(&parser_kind(&["Term", "explicit"]))
                                    && self.lambda_syntax(syntax)?.is_some()
                                {
                                    // Unlike a bare explicit constant, a lambda
                                    // needs its expected telescope while its
                                    // written binders are elaborated.
                                    tasks.push(Task::BinderNext(
                                        self.start_telescope(syntax, expected, true)?,
                                    ));
                                    continue;
                                }
                                let (head, explicit) = self.explicit_application_head(syntax)?;
                                if explicit {
                                    tasks.push(Task::StartApplication(
                                        syntax,
                                        head,
                                        &[],
                                        expected,
                                        true,
                                    ));
                                    continue;
                                }
                                if let Syntax::Node { kind, args, .. } = syntax {
                                    if kind == &Name::from_components(["choice"]) {
                                        return Ok(Step::SyntaxChoice {
                                            alternatives: args,
                                            arguments: None,
                                            expected,
                                            explicit: false,
                                        });
                                    }
                                    if kind == &parser_kind(&["Term", "set_option"]) {
                                        let (body, options) = self.enter_source_options(args)?;
                                        tasks.push(Task::RestoreOptions(options));
                                        tasks.push(Task::Visit(body, expected, finish));
                                        continue;
                                    }
                                    if kind == &parser_kind(&["Term", "open"]) {
                                        let instance_start = self.instance_goals.len();
                                        let (body, saved_scope) = self.enter_source_open(args)?;
                                        tasks.push(Task::RestoreScope(saved_scope, instance_start));
                                        tasks.push(Task::Visit(body, expected, finish));
                                        continue;
                                    }
                                    if kind == &parser_kind(&["Term", "recursiveContextCapture"]) {
                                        let [body] = args.as_slice() else {
                                            return Err(failure(SourceInferenceError::Scope));
                                        };
                                        tasks.push(Task::CaptureRecursiveContext);
                                        tasks.push(Task::Visit(body, expected, finish));
                                        continue;
                                    }
                                    // A whole `do` block (`do_notation::expand_do_node`): a known
                                    // expected type must name a monad application, the pin's
                                    // `extractMonadInfo` (`Lean/Elab/Do/Basic.lean:743-757`), and
                                    // the block is elaborated at that application. An unknown type
                                    // is left to its binds.
                                    if kind == &parser_kind(&["Term", "nativeDoBlock"]) {
                                        let [body] = args.as_slice() else {
                                            return Err(failure(SourceInferenceError::Scope));
                                        };
                                        let original = expected;
                                        let expected = match &original {
                                            Some(type_) => self
                                                .do_expected_monad_type(type_)?
                                                .ok_or_else(|| {
                                                    failure(
                                                    SourceInferenceError::DoExpectedTypeNotMonad,
                                                )
                                                })?,
                                            None => self.do_unknown_monad_type()?,
                                        };
                                        // The pin's block always builds `pure` for its result
                                        // (`DoElemCont.mkPure`, then `mkBindUnlessPure`, vendored
                                        // `Lean/Elab/Do/Basic.lean:272-302, 512-525`). That asks for a
                                        // `Pure m` instance even where the bind is then contracted away,
                                        // so a block at a monad without one is refused there.
                                        if let Some(monad) = self.do_monad(&expected)? {
                                            let pure = self.do_operation(false, Some(monad))?;
                                            let type_ = self.whnf(&pure.type_)?;
                                            let ExprNode::ForallE {
                                                binder_type,
                                                binder_info: BinderInfo::InstImplicit,
                                                ..
                                            } = type_.node()
                                            else {
                                                return Err(failure(SourceInferenceError::Scope));
                                            };
                                            self.instance_hole(binder_type.clone())?;
                                        }
                                        // A fresh monad/result must not erase the original
                                        // declaration result family. Relate them only after
                                        // the action determines the monad, so a flex-flex
                                        // equation cannot select that family as the monad.
                                        if let Some(original) = original {
                                            tasks.push(Task::DoBlockResult(original));
                                        }
                                        tasks.push(Task::Visit(body, Some(expected), finish));
                                        continue;
                                    }
                                    if kind == &parser_kind(&["Term", "nativeDoForCollection"]) {
                                        let [collection] = args.as_slice() else {
                                            return Err(failure(SourceInferenceError::Scope));
                                        };
                                        tasks.push(Task::ForCollection(expected));
                                        tasks.push(Task::Visit(collection, None, true));
                                        continue;
                                    }
                                    // A reassignment's type: the type of the variable it replaces
                                    // (`do_notation::mutation`).
                                    if kind == &parser_kind(&["Term", "nativeDoTypeOf"]) {
                                        let [Syntax::Ident { val, .. }] = args.as_slice() else {
                                            return Err(failure(SourceInferenceError::Scope));
                                        };
                                        let local =
                                            self.txn.lctx.find_by_user_name(val).ok_or_else(
                                                || failure(SourceInferenceError::Scope),
                                            )?;
                                        let value = self.instantiate(&local.type_.clone())?;
                                        let type_ = self.known_type(&value)?.ok_or_else(|| {
                                            failure(SourceInferenceError::ExpectedType)
                                        })?;
                                        let term = Typed { value, type_ };
                                        values.push(if finish {
                                            self.finish_term(term, expected.as_ref())?
                                        } else {
                                            term
                                        });
                                        continue;
                                    }
                                    if kind == &parser_kind(&["Term", "nativeDoJoin"]) {
                                        let (name, suffix, body) = do_notation::join_parts(args)?;
                                        tasks.push(Task::DoJoinValue(name, body, expected.clone()));
                                        tasks.push(Task::Visit(suffix, expected, true));
                                        continue;
                                    }
                                    if kind == &parser_kind(&["Term", "nativeDoBindJoin"]) {
                                        let (name, continuation, body) =
                                            do_notation::join_parts(args)?;
                                        let result_type = match expected {
                                            Some(expected) => expected,
                                            None => {
                                                let sort = self.type_expected()?;
                                                self.hole(sort)?
                                            }
                                        };
                                        let annotation =
                                            do_notation::bind_join_domain(continuation)?;
                                        tasks.push(Task::DoBindJoinStart(
                                            name,
                                            continuation,
                                            body,
                                            result_type,
                                            annotation.is_some(),
                                        ));
                                        if let Some(annotation) = annotation {
                                            tasks.push(Task::Visit(
                                                annotation,
                                                Some(self.type_expected()?),
                                                true,
                                            ));
                                        }
                                        continue;
                                    }
                                    if kind == &parser_kind(&["Term", "nativeDoNestedAnnotation"]) {
                                        let [annotation, body] = args.as_slice() else {
                                            return Err(failure(SourceInferenceError::Scope));
                                        };
                                        tasks
                                            .push(Task::DoNestedAnnotation(body, expected, finish));
                                        tasks.push(Task::Visit(
                                            annotation,
                                            Some(self.type_expected()?),
                                            true,
                                        ));
                                        continue;
                                    }
                                    if kind == &parser_kind(&["Term", "nativeDoRepeatDefault"]) {
                                        let [normal, fallback] = args.as_slice() else {
                                            return Err(failure(SourceInferenceError::Scope));
                                        };
                                        let body =
                                            if self.do_repeat_needs_fallback(expected.as_ref())? {
                                                fallback
                                            } else {
                                                normal
                                            };
                                        tasks.push(Task::Visit(body, expected, finish));
                                        continue;
                                    }
                                    let repeat =
                                        kind == &parser_kind(&["Term", "nativeDoRepeatResult"]);
                                    if repeat {
                                        let [action, _] = args.as_slice() else {
                                            return Err(failure(SourceInferenceError::Scope));
                                        };
                                        if !self.do_repeat_needs_fallback(expected.as_ref())? {
                                            tasks.push(Task::Visit(action, expected, finish));
                                            continue;
                                        }
                                    }
                                    if repeat
                                        || kind == &parser_kind(&["Term", "nativeDoBind"])
                                        || kind == &parser_kind(&["Term", "nativeDoPure"])
                                        || kind == &parser_kind(&["Term", "nativeDoNestedAction"])
                                    {
                                        let nested =
                                            kind == &parser_kind(&["Term", "nativeDoNestedAction"]);
                                        let bind = repeat
                                            || nested
                                            || kind == &parser_kind(&["Term", "nativeDoBind"]);
                                        if args.len() != if bind { 2 } else { 1 } {
                                            return Err(failure(SourceInferenceError::Scope));
                                        }
                                        if !bind {
                                            // Check the value before creating Pure's dictionary.
                                            // Its type can determine the monad's universe, as in
                                            // `Id.run do return (42 : Nat)`. Keep the written
                                            // result parameter even for a noninjective monad.
                                            let value_type =
                                                self.do_pure_result_type(expected.as_ref())?;
                                            tasks.push(Task::DoPureValue(expected));
                                            tasks.push(match value_type {
                                                Some(type_) => {
                                                    Task::CheckArgument(&args[0], type_, false)
                                                }
                                                None => Task::Visit(&args[0], None, true),
                                            });
                                            continue;
                                        }
                                        let monad = match &expected {
                                            Some(type_) => self.do_monad(type_)?,
                                            None => None,
                                        };
                                        if bind && monad.is_none() && !nested {
                                            tasks.push(Task::DoAction(&args[1..], expected));
                                            tasks.push(Task::Visit(&args[0], None, true));
                                        } else {
                                            let function = self.do_operation(bind, monad)?;
                                            let function = if nested {
                                                self.do_nested_action_function(function, &args[1])?
                                            } else {
                                                function
                                            };
                                            tasks.push(Task::Apply(
                                                function,
                                                Arguments::Plain(args),
                                                expected,
                                                false,
                                            ));
                                        }
                                        continue;
                                    }
                                    if kind == &parser_kind(&["Term", "privateDecl"]) {
                                        let [keyword, inner] = args.as_slice() else {
                                            return Err(NatDefinitionElabError::UnexpectedSyntax {
                                                expected: "private_decl% followed by a term",
                                            });
                                        };
                                        expect_atom(
                                            keyword,
                                            "private_decl%",
                                            "private_decl% keyword",
                                        )?;
                                        if self.private_auxiliary_declarations
                                            || self.private_decl_world.is_none()
                                        {
                                            tasks.push(Task::Visit(inner, expected, finish));
                                        } else {
                                            let state = self.enter_private_decl(
                                                expected.is_none()
                                                    && matches!(inner, Syntax::Ident { .. }),
                                            )?;
                                            tasks.push(Task::PrivateDecl(Box::new(state)));
                                            tasks.push(Task::Visit(inner, expected, true));
                                        }
                                        continue;
                                    }
                                    if kind == &parser_kind(&["Term", "matrixScope"]) {
                                        let [rows, body] = args.as_slice() else {
                                            return Err(failure(SourceInferenceError::Scope));
                                        };
                                        let mut names = Vec::new();
                                        for row in
                                            expect_null_args(rows, "pattern coverage witnesses")?
                                        {
                                            self.tick()?;
                                            let Syntax::Ident { val, .. } = row else {
                                                return Err(failure(SourceInferenceError::Scope));
                                            };
                                            names.push(val.clone());
                                        }
                                        tasks.push(Task::MatrixScope(names));
                                        tasks.push(Task::Visit(body, expected, finish));
                                        continue;
                                    }
                                    let pattern_equality =
                                        kind == &parser_kind(&["Term", "matrixAliasWithEquality"]);
                                    if pattern_equality
                                        || kind == &parser_kind(&["Term", "matrixAlias"])
                                    {
                                        let [Syntax::Ident { val: name, .. }, subject, body] =
                                            args.as_slice()
                                        else {
                                            return Err(failure(SourceInferenceError::Scope));
                                        };
                                        // A name written at a promoted parameter position
                                        // (`| .done k, _`): the pin's type mismatch.
                                        if let Syntax::Ident { val: column, .. } = subject
                                            && self.inaccessible_columns.contains(column)
                                        {
                                            return Err(failure(SourceInferenceError::Match(
                                                matching::MatchError::InaccessibleParameter,
                                            )));
                                        }
                                        let value = self.atom(subject, None)?;
                                        if !matches!(value.value.node(), ExprNode::FVar { .. }) {
                                            return Err(failure(SourceInferenceError::Scope));
                                        }
                                        let saved = self.txn.lctx.clone();
                                        let id = FVarId(self.fresh_name()?);
                                        self.txn.lctx.add_let(
                                            id.clone(),
                                            name.clone(),
                                            value.type_.clone(),
                                            value.value.clone(),
                                        );
                                        self.matrix_aliases.insert(id.clone(), value.value.clone());
                                        if pattern_equality {
                                            self.pattern_equality_aliases.insert(id.clone());
                                        } else if self.traces.enabled() {
                                            // A tactic alternative can observe this local after
                                            // elaboration has exited the matrix alias's scope.
                                            self.trace_pattern_aliases.insert(id.clone());
                                        }
                                        tasks.push(Task::LetBody(
                                            saved,
                                            id,
                                            name.clone(),
                                            value,
                                            LetKind::Let,
                                        ));
                                        tasks.push(Task::Visit(body, expected, finish));
                                        continue;
                                    }
                                    if kind == &parser_kind(&["Term", "matrixNamedEq"]) {
                                        let [
                                            Syntax::Ident { val: eq_name, .. },
                                            alias_syntax @ Syntax::Ident {
                                                val: alias_name, ..
                                            },
                                            rhs_syntax,
                                            body,
                                        ] = args.as_slice()
                                        else {
                                            return Err(failure(SourceInferenceError::Scope));
                                        };
                                        let lhs = self.atom(alias_syntax, None)?;
                                        let lhs_type = self.instantiate(&lhs.type_)?;
                                        tasks.push(Task::MatrixNamedEq {
                                            eq_name: eq_name.clone(),
                                            alias_name: alias_name.clone(),
                                            lhs,
                                            body,
                                            expected,
                                            finish,
                                        });
                                        tasks.push(Task::Visit(rhs_syntax, Some(lhs_type), true));
                                        continue;
                                    }
                                    if kind == &parser_kind(&["Term", "matrixBranch"]) {
                                        let [Syntax::Ident { val, .. }, body] = args.as_slice()
                                        else {
                                            return Err(failure(SourceInferenceError::Scope));
                                        };
                                        self.matrix_rows.insert(val.clone());
                                        let previous = self.enter_local_function_row(val);
                                        let locals = self.hide_matched_columns(val)?;
                                        tasks.push(Task::RestoreLocalFunctionRow(previous, locals));
                                        tasks.push(Task::Visit(body, expected, finish));
                                        continue;
                                    }
                                    let hint_only =
                                        kind == &parser_kind(&["Term", "matrixTypeHint"]);
                                    if hint_only
                                        || kind == &parser_kind(&["Term", "matrixTypeCheck"])
                                    {
                                        let [subject, annotation, body] = args.as_slice() else {
                                            return Err(failure(SourceInferenceError::Scope));
                                        };
                                        if hint_only {
                                            let value = self.atom(subject, None)?;
                                            let subject_type = self.whnf(&value.type_)?;
                                            if !matches!(subject_type.node(), ExprNode::MVar { .. })
                                            {
                                                tasks.push(Task::Visit(body, expected, finish));
                                                continue;
                                            }
                                        }
                                        tasks.push(Task::MatrixTypeCheck {
                                            subject,
                                            body,
                                            expected,
                                            finish,
                                            hint_only,
                                        });
                                        tasks.push(Task::Visit(
                                            annotation,
                                            Some(self.type_expected()?),
                                            true,
                                        ));
                                        continue;
                                    }
                                    if kind == &parser_kind(&["Term", "forall"])
                                        || kind == &parser_kind(&["Term", "fun"])
                                        || kind == &parser_kind(&["Term", "depArrow"])
                                    {
                                        let lambda = kind == &parser_kind(&["Term", "fun"]);
                                        tasks.push(Task::BinderNext(
                                            self.start_telescope(syntax, expected, lambda)?,
                                        ));
                                        continue;
                                    }
                                    if kind == &parser_kind(&["Term", "nofun"]) {
                                        tasks.push(Task::Proof(
                                            self.start_empty_function(syntax, expected)?,
                                        ));
                                        continue;
                                    }
                                    if kind == &parser_kind(&["Term", "nomatch"]) {
                                        let items = self.nomatch_discriminants(syntax)?;
                                        let arguments = Arguments::Separated(items, &[","]);
                                        let (first, remaining) = arguments
                                            .split_first()
                                            .expect("nonempty discriminants");
                                        tasks.push(Task::NomatchDiscriminant(
                                            remaining,
                                            Vec::new(),
                                            expected,
                                        ));
                                        tasks.push(Task::Visit(first, None, true));
                                        continue;
                                    }
                                    // The pin's first elaboration of a pattern matrix's atomic
                                    // discriminants (`deprecated.rs`), then its first input.
                                    if kind == &parser_kind(&["Term", deprecated::RECHECK]) {
                                        let [identifiers, value] = args.as_slice() else {
                                            return Err(failure(SourceInferenceError::Scope));
                                        };
                                        let identifiers = expect_null_args(
                                            identifiers,
                                            "rechecked discriminants",
                                        )?;
                                        self.recheck_identifiers(identifiers)?;
                                        tasks.push(Task::Visit(value, expected, finish));
                                        continue;
                                    }
                                    if kind == &parser_kind(&["Term", "match"])
                                        && let Some(term) = self.try_elaborate_quotation_match(
                                            syntax,
                                            expected.as_ref(),
                                            finish,
                                        )?
                                    {
                                        values.push(term);
                                        continue;
                                    }
                                    if kind == &parser_kind(&["Term", "match"])
                                        && let Some(term) = self.try_elaborate_inline_matcher(
                                            syntax,
                                            expected.as_ref(),
                                            finish,
                                        )?
                                    {
                                        values.push(term);
                                        continue;
                                    }
                                    if kind == &parser_kind(&["Term", "match"])
                                        && self.complex_pattern_match_for_elab(syntax)?
                                    {
                                        return Ok(Step::Rewritten {
                                            syntax: self.compile_deferred_pattern_matrix(syntax)?,
                                            expected,
                                            finish,
                                        });
                                    }
                                    if kind == &parser_kind(&["Term", "match"])
                                        || kind == &parser_kind(&["Term", "matchMatrix"])
                                        || kind == &parser_kind(&["Term", "ifThenElse"])
                                        || kind == &Name::from_components(["termIfThenElse"])
                                        || kind == &Name::from_components(["termDepIfThenElse"])
                                    {
                                        let parts = self.match_parts(syntax)?;
                                        self.recheck_written_discriminant(&parts)?;
                                        if let Some(motive) = parts.motive {
                                            let sort = self.type_expected()?;
                                            tasks.push(Task::MatchMotive(parts, expected));
                                            tasks.push(Task::Visit(motive, Some(sort), true));
                                        } else {
                                            let discriminant = parts.discriminant;
                                            tasks.push(Task::MatchDiscriminant(
                                                parts, expected, None,
                                            ));
                                            tasks.push(Task::Visit(discriminant, None, true));
                                        }
                                        continue;
                                    }
                                    // `bif c then a else b` is `cond c a b` (`Init/Notation.lean`).
                                    if kind == &Name::from_components(["boolIfThenElse"]) {
                                        let parts =
                                            expect_node(syntax, kind, 6, "boolean conditional")?;
                                        expect_atom(&parts[0], "bif", "boolean conditional")?;
                                        expect_atom(&parts[2], "then", "boolean conditional")?;
                                        expect_atom(&parts[4], "else", "boolean conditional")?;
                                        let function =
                                            self.constant(&Name::from_components(["cond"]))?;
                                        tasks.push(Task::Apply(
                                            function,
                                            Arguments::Separated(&parts[1..], &["then", "else"]),
                                            expected,
                                            false,
                                        ));
                                        continue;
                                    }
                                    if syntax_quot::is_quotation_syntax(syntax) {
                                        let term = self.elaborate_syntax_quotation(
                                            syntax,
                                            expected.as_ref(),
                                        )?;
                                        values.push(if finish {
                                            self.finish_term(term, expected.as_ref())?
                                        } else {
                                            term
                                        });
                                        continue;
                                    }
                                    if kind == &parser_kind(&["Term", "subst"]) {
                                        return Ok(Step::Substitute {
                                            args,
                                            expected,
                                            finish,
                                        });
                                    }
                                    if kind == &Name::from_components(["Lean", "modCast"]) {
                                        let term = self.mod_cast(args, expected.as_ref())?;
                                        values.push(if finish {
                                            self.finish_term(term, expected.as_ref())?
                                        } else {
                                            term
                                        });
                                        continue;
                                    }
                                    if kind == &parser_kind(&["Term", "inferInstanceAs"]) {
                                        let term = self
                                            .elaborate_infer_instance_as(args, expected.as_ref())?;
                                        values.push(if finish {
                                            self.finish_term(term, expected.as_ref())?
                                        } else {
                                            term
                                        });
                                        continue;
                                    }
                                    // The annotation is transparent to typing, but must survive in
                                    // the term: both native and exported simp indexes read it.
                                    // `Lean/Elab/BuiltinNotation.lean`, `elabNoindex`.
                                    if kind == &parser_kind(&["Term", "noindex"]) {
                                        let parts = expect_node(syntax, kind, 2, "no_index")?;
                                        expect_atom(&parts[0], "no_index", "no_index")?;
                                        tasks.push(Task::Noindex);
                                        tasks.push(Task::Visit(&parts[1], expected, finish));
                                        continue;
                                    }
                                    // `Lean/Elab/BuiltinNotation.lean:106`, `elabBorrowed`:
                                    // `@& e` elaborates `e` with the expected type and wraps it in
                                    // `mkAnnotation `borrowed` (transparent to typing, preserved
                                    // in declaration types for the compiler/ABI surface).
                                    if kind == &parser_kind(&["Term", "borrowed"]) {
                                        let parts = expect_node(syntax, kind, 2, "borrowed")?;
                                        expect_atom(&parts[0], "@&", "borrowed")?;
                                        tasks.push(Task::Borrowed);
                                        tasks.push(Task::Visit(&parts[1], expected, finish));
                                        continue;
                                    }
                                    // `e |>.f args` is `(e).f args` (`Term.pipeProj`'s macro,
                                    // `Lean/Elab/BuiltinNotation.lean`).
                                    if kind == &parser_kind(&["Term", "pipeProj"]) {
                                        let parts =
                                            expect_node(syntax, kind, 5, "pipeline projection")?;
                                        expect_atom(&parts[1], "|>.", "pipeline projection")?;
                                        expect_empty_null(&parts[3], "pipeline projection")?;
                                        let field = record_terms::projection_field(&parts[2])?;
                                        let arguments = expect_null_args(
                                            &parts[4],
                                            "pipeline projection arguments",
                                        )?;
                                        tasks.push(Task::Projection(
                                            field, &parts[2], arguments, expected, false, finish,
                                        ));
                                        tasks.push(Task::Visit(&parts[0], None, true));
                                        continue;
                                    }
                                    if kind == &parser_kind(&["Term", "proj"]) {
                                        let parts =
                                            expect_node(syntax, kind, 3, "field projection")?;
                                        expect_atom(&parts[1], ".", "field dot")?;
                                        let field = record_terms::projection_field(&parts[2])?;
                                        tasks.push(Task::Projection(
                                            field,
                                            syntax,
                                            &[],
                                            expected,
                                            false,
                                            finish,
                                        ));
                                        tasks.push(Task::Visit(&parts[0], None, true));
                                        continue;
                                    }
                                    if kind == &parser_kind(&["Term", "suffices"]) {
                                        let (name, annotation, witness, continuation) =
                                            self.suffices_parts(args)?;
                                        // Backward chaining checks the last source term
                                        // first. The proposed fact is not in its own scope.
                                        tasks.push(Task::LetAnnotation(
                                            name,
                                            witness,
                                            continuation,
                                            expected,
                                            LetKind::Have,
                                        ));
                                        tasks.push(Task::Visit(
                                            annotation,
                                            Some(self.type_expected()?),
                                            true,
                                        ));
                                        continue;
                                    }
                                    if kind == &parser_kind(&["Term", "show"]) {
                                        let parts = expect_node(syntax, kind, 3, "show term")?;
                                        expect_atom(&parts[0], "show", "show keyword")?;
                                        let value = if parts[2].kind()
                                            == Some(&parser_kind(&["Term", "byTactic'"]))
                                        {
                                            &parts[2]
                                        } else {
                                            let rhs = expect_node(
                                                &parts[2],
                                                &parser_kind(&["Term", "fromTerm"]),
                                                2,
                                                "show value",
                                            )?;
                                            expect_atom(&rhs[0], "from", "show separator")?;
                                            &rhs[1]
                                        };
                                        tasks.push(Task::Ascription(value, expected, true));
                                        tasks.push(Task::Visit(
                                            &parts[1],
                                            Some(self.type_expected()?),
                                            true,
                                        ));
                                        continue;
                                    }
                                    // `↑e` (`elabCoe`, vendored `Lean/Elab/BuiltinNotation.lean:21-27`):
                                    // `tryPostponeIfNoneOrMVar expectedType?`, then elaborate `e`
                                    // without an expected type and coerce to the expected type.
                                    if kind == &Name::from_components(["coeNotation"]) {
                                        let parts =
                                            expect_node(syntax, kind, 2, "coercion notation")?;
                                        expect_atom(&parts[0], "↑", "coercion arrow")?;
                                        if self.overload_depth == 0
                                            && let Some(exp) = &expected
                                        {
                                            let exp_inst = self.instantiate(exp)?;
                                            if matches!(exp_inst.node(), ExprNode::MVar { .. }) {
                                                let hole = self.hole(exp_inst.clone())?;
                                                self.postponed_substs.push(
                                                    subst::PostponedSubst::coe_notation(
                                                        hole.clone(),
                                                        exp_inst.clone(),
                                                        parts.to_vec(),
                                                        self.txn.lctx.clone(),
                                                        self.txn.options.clone(),
                                                    ),
                                                );
                                                values.push(Typed {
                                                    value: hole,
                                                    type_: exp_inst,
                                                });
                                                continue;
                                            }
                                        }
                                        tasks.push(Task::Coerced(expected));
                                        tasks.push(Task::Visit(&parts[1], None, true));
                                        continue;
                                    }
                                    if kind == &parser_kind(&["Term", "noImplicitLambda"]) {
                                        // `elabNoImplicitLambda` (the pinned BuiltinTerm.lean)
                                        // annotates only this term's expected type. Retain the
                                        // caller's finishing policy when the wrapper is a callee.
                                        let parts =
                                            expect_node(syntax, kind, 2, "no implicit lambda")?;
                                        expect_atom(
                                            &parts[0],
                                            "no_implicit_lambda%",
                                            "no implicit lambda keyword",
                                        )?;
                                        tasks.push(Task::RestoreImplicitLambda(
                                            self.no_implicit_lambda_types.len(),
                                        ));
                                        if let Some(type_) = &expected {
                                            let type_ = self.instantiate(type_)?;
                                            self.no_implicit_lambda_types.push(type_);
                                        }
                                        tasks.push(Task::Visit(&parts[1], expected, finish));
                                        continue;
                                    }
                                    if kind == &parser_kind(&["Term", "typeAscription"]) {
                                        let parts =
                                            expect_node(syntax, kind, 5, "term ascription")?;
                                        expect_atom(&parts[2], ":", "ascription colon")?;
                                        match expect_null_args(&parts[3], "ascribed type")? {
                                            [annotation] => {
                                                tasks.push(Task::Ascription(
                                                    &parts[1], expected, false,
                                                ));
                                                tasks.push(Task::Visit(
                                                    annotation,
                                                    Some(self.type_expected()?),
                                                    true,
                                                ));
                                            }
                                            [] => {
                                                // `(e :)` (`elabTypeAscription`,
                                                // Lean/Elab/BuiltinNotation.lean:433-435):
                                                // elaborate `e` without an expected type under
                                                // `withSynthesize (postpone := .no)`, then check
                                                // against the outer expected type.
                                                let saved_goals =
                                                    std::mem::take(&mut self.instance_goals);
                                                tasks.push(Task::EmptyAscription(
                                                    &parts[1],
                                                    expected,
                                                    saved_goals,
                                                ));
                                                tasks.push(Task::Visit(&parts[1], None, true));
                                            }
                                            _ => {
                                                return Err(failure(SourceInferenceError::Scope));
                                            }
                                        }
                                        continue;
                                    }
                                    if kind == &parser_kind(&["Term", "structInst"]) {
                                        let parts = self.record_parts(syntax)?;
                                        if let Some(annotation) = parts.annotation {
                                            tasks.push(Task::RecordType(parts, expected));
                                            tasks.push(Task::Visit(
                                                annotation,
                                                Some(self.type_expected()?),
                                                true,
                                            ));
                                        } else {
                                            tasks.push(Task::RecordPrepare(
                                                parts,
                                                expected,
                                                Vec::new(),
                                            ));
                                        }
                                        continue;
                                    }
                                    if kind == &Name::from_components(["Lean", "calc"])
                                        || kind == &Name::from_components(["Lean", "calcTactic"])
                                    {
                                        tasks.push(Task::CalcNext(
                                            self.start_calculation(syntax, expected)?,
                                        ));
                                        continue;
                                    }
                                    if kind == &parser_kind(&["Term", "byTactic"])
                                        || kind == &parser_kind(&["Term", "byTactic'"])
                                    {
                                        // Only the single root `by ...` being forced by
                                        // `resume_postponed_tactics_from` skips deferral;
                                        // nested `by ...` blocks inside it (e.g. `by omega`
                                        // inside `by rintro ...; exact ⟨m, by omega, w⟩`)
                                        // must still postpone while their own target or
                                        // local hypotheses hold open expression metavariables.
                                        let forcing_this = std::mem::replace(
                                            &mut self.forcing_postponed_tactic,
                                            false,
                                        );
                                        if let Some(target) = expected.as_ref() {
                                            let inst = self.instantiate(target)?;
                                            let simpa_defer = self.postpone_simpa_tactics > 0
                                                && self.postpone_simpa_lctx_len
                                                    == Some(self.txn.lctx.len());
                                            // Defer `by ...` whenever its expected type or a local
                                            // hypothesis in scope still contains open expression
                                            // metavariables (e.g. `⟨m, by omega, w⟩` or
                                            // `fun m (h : m < ?k) => p m (by omega)`), mirroring
                                            // Lean 4's `elabByTactic` synthetic mvar.
                                            let open_mvar_defer = !forcing_this
                                                && (inst.has_expr_mvar()
                                                    || self.current_lctx_has_open_expr_mvar()?);
                                            if simpa_defer || open_mvar_defer {
                                                let deferred =
                                                    self.defer_postponed_tactic(syntax, inst)?;
                                                values.push(deferred);
                                                continue;
                                            }
                                        }
                                        let expected_is_prop =
                                            if let Some(expected) = expected.as_ref() {
                                                let inst = self.instantiate(expected)?;
                                                match self.known_type(&inst)? {
                                                    Some(sort) => matches!(
                                                        self.whnf(&sort)?.node(),
                                                        ExprNode::Sort { level }
                                                            if level.normalize().is_zero()
                                                    ),
                                                    None => false,
                                                }
                                            } else {
                                                false
                                            };
                                        let private_proof = !self.private_auxiliary_declarations
                                            && self.private_decl_world.is_some()
                                            && self.allow_auxiliary_declarations
                                            && (self.aux_names.is_some()
                                                || self.diagnostic_declaration.is_some())
                                            && !self.backward_proofs_in_public()
                                            && expected_is_prop;
                                        if private_proof {
                                            if let Some(reused) = self
                                                .try_reuse_private_proof_tactic(
                                                    syntax,
                                                    expected.as_ref(),
                                                )?
                                            {
                                                values.push(if finish {
                                                    self.finish_term(reused, expected.as_ref())?
                                                } else {
                                                    reused
                                                });
                                                continue;
                                            }
                                            let state =
                                                self.enter_private_proof_tactic(Some(syntax))?;
                                            tasks.push(Task::PrivateDecl(Box::new(state)));
                                        }
                                        tasks
                                            .push(Task::RestoreMacroTerms(self.tactic_macro_terms));
                                        self.tactic_macro_terms += 1;
                                        tasks
                                            .push(Task::Proof(self.start_proof(syntax, expected)?));
                                        continue;
                                    }
                                    if kind == &parser_kind(&["Term", "let"])
                                        || kind == &parser_kind(&["Term", "have"])
                                        || kind == &parser_kind(&["Term", "let_fun"])
                                        || kind == &parser_kind(&["Term", "letrec"])
                                        || kind == &parser_kind(&["Term", "letI"])
                                        || kind == &parser_kind(&["Term", "haveI"])
                                    {
                                        // `letI`/`haveI` elaborate as `let`/`have` and then inline
                                        // the value (`Lean/Elab/BuiltinNotation.lean`).
                                        let inline = kind == &parser_kind(&["Term", "letI"])
                                            || kind == &parser_kind(&["Term", "haveI"]);
                                        let binding = self.let_parts(kind, args)?;
                                        let parameters = !expect_null_args(
                                            binding.parameters,
                                            "local function parameters",
                                        )?
                                        .is_empty();
                                        if inline && parameters {
                                            return Err(NatDefinitionElabError::UnexpectedSyntax {
                                                expected: "an inlined local without parameters",
                                            });
                                        }
                                        if binding.recursive || parameters {
                                            return Ok(Step::StartLocalFunction(binding, expected));
                                        }
                                        let local_functions::Binding {
                                            name,
                                            opaque,
                                            annotation,
                                            value,
                                            body,
                                            ..
                                        } = binding;
                                        let binding_kind = match (opaque, inline) {
                                            (false, false) => LetKind::Let,
                                            (true, false) => LetKind::Have,
                                            (false, true) => LetKind::LetI,
                                            (true, true) => LetKind::HaveI,
                                        };
                                        if let Some(annotation) = annotation {
                                            tasks.push(Task::LetAnnotation(
                                                name,
                                                value,
                                                body,
                                                expected,
                                                binding_kind,
                                            ));
                                            tasks.push(Task::Visit(
                                                annotation,
                                                Some(self.type_expected()?),
                                                true,
                                            ));
                                        } else if self.let_match_waits(value)? {
                                            let sort = self.type_expected()?;
                                            let type_ = self.hole(sort)?;
                                            let hole = self.hole(type_.clone())?;
                                            tasks.push(Task::LetMatch(
                                                value,
                                                hole.clone(),
                                                type_.clone(),
                                            ));
                                            tasks.push(Task::LetValue(
                                                name,
                                                None,
                                                body,
                                                expected,
                                                binding_kind,
                                            ));
                                            values.push(Typed { value: hole, type_ });
                                        } else {
                                            tasks.push(Task::LetValue(
                                                name,
                                                None,
                                                body,
                                                expected,
                                                binding_kind,
                                            ));
                                            let value_expected = if value.kind()
                                                == Some(&parser_kind(&["Term", "byTactic"]))
                                                || value.kind()
                                                    == Some(&parser_kind(&["Term", "byTactic'"]))
                                            {
                                                let sort = self.type_expected()?;
                                                Some(self.hole(sort)?)
                                            } else {
                                                None
                                            };
                                            tasks.push(Task::Visit(value, value_expected, true));
                                        }
                                        continue;
                                    }
                                    if kind == &parser_kind(&["Term", "arrow"]) {
                                        let [domain, arrow, codomain] = args.as_slice() else {
                                            return Err(failure(SourceInferenceError::Scope));
                                        };
                                        if !matches!(arrow, Syntax::Atom { val, .. } if val == "->" || val == "→")
                                        {
                                            return Err(failure(SourceInferenceError::Scope));
                                        }
                                        tasks.push(Task::Arrow(expected));
                                        tasks.push(Task::Visit(
                                            codomain,
                                            Some(self.type_expected()?),
                                            true,
                                        ));
                                        tasks.push(Task::Visit(
                                            domain,
                                            Some(self.type_expected()?),
                                            true,
                                        ));
                                        continue;
                                    }
                                    // Explicit operator elaborators resolve the authored
                                    // identifier, including local functions. Builtin notation
                                    // whose function is absent keeps the seed bridge below.
                                    let notation = operators::pin_notation(kind);
                                    if operators::explicit_operator(kind).is_some()
                                        || match notation {
                                            Some(notation) => {
                                                self.pin_notation_available(notation)?
                                            }
                                            None => false,
                                        }
                                    {
                                        let tree = self.operator_tree(syntax, notation)?;
                                        let leaves = tree.leaves.clone();
                                        let in_order = self.well_founded_continuation().is_some();
                                        let postponed: Vec<bool> = leaves
                                            .iter()
                                            .map(|leaf| operators::postponed_leaf(leaf, in_order))
                                            .collect();
                                        tasks.push(Task::Operator(
                                            tree,
                                            expected,
                                            postponed.clone(),
                                        ));
                                        for (leaf, postpone) in
                                            leaves.into_iter().zip(postponed).rev()
                                        {
                                            if !postpone {
                                                tasks.push(Task::Visit(leaf, None, true));
                                            }
                                        }
                                        continue;
                                    }
                                    if kind == &parser_kind(&["Term", "anonymousCtor"]) {
                                        let parts =
                                            expect_node(syntax, kind, 3, "anonymous constructor")?;
                                        expect_atom(
                                            &parts[0],
                                            "⟨",
                                            "anonymous constructor opener",
                                        )?;
                                        expect_atom(
                                            &parts[2],
                                            "⟩",
                                            "anonymous constructor closer",
                                        )?;
                                        let elements = expect_null_args(
                                            &parts[1],
                                            "anonymous constructor fields",
                                        )?;
                                        for (index, element) in elements.iter().enumerate() {
                                            if index % 2 == 1 {
                                                expect_atom(element, ",", "field separator")?;
                                            }
                                        }
                                        let provided = elements.len().div_ceil(2);
                                        let function = match self
                                        .anonymous_constructor(expected.as_ref(), provided)
                                    {
                                        Err(NatDefinitionElabError::Inference(
                                            SourceInferenceError::AnonymousCtor(
                                                anonymous_ctor::AnonymousCtorError::NestedFieldsUnsupported {
                                                    explicit,
                                                    ..
                                                },
                                            ),
                                        )) => {
                                            // The pin's rewrite: the extra arguments become one
                                            // `⟨…⟩` for the last explicit field.
                                            return Ok(Step::Rewritten {
                                                syntax: anonymous_ctor::nest_fields(elements, explicit),
                                                expected,
                                                finish: true,
                                            });
                                        }
                                        Ok(function) => function,
                                        Err(problem) => {
                                            let blocker = self.notation_type_unavailable(
                                                &problem,
                                                expected.as_ref(),
                                            )?;
                                            let owned = match blocker.as_ref() {
                                                Some(id) => {
                                                    match_receiver_is_owned(self, &attempts, id)?
                                                }
                                                None => false,
                                            };
                                            if !owned
                                                && let Some(term) = self.postpone_expected_notation(
                                                    syntax,
                                                    expected.as_ref(),
                                                    finish,
                                                    &problem,
                                                )?
                                            {
                                                values.push(term);
                                                continue;
                                            }
                                            blocked_application = blocker;
                                            return Err(problem);
                                        }
                                    };
                                        tasks.push(Task::Apply(
                                            function,
                                            Arguments::Separated(elements, &[","]),
                                            expected,
                                            false,
                                        ));
                                        continue;
                                    }
                                    if kind == &Name::str(Name::anonymous(), "term¬_") {
                                        let parts =
                                            expect_node(syntax, kind, 2, "propositional negation")?;
                                        expect_atom(&parts[0], "¬", "negation prefix")?;
                                        let function =
                                            self.constant(&Name::from_components(["Not"]))?;
                                        tasks.push(Task::Apply(
                                            function,
                                            Arguments::Plain(&parts[1..]),
                                            expected,
                                            false,
                                        ));
                                        continue;
                                    }
                                    // `"!" b:40 => not b` and `prefix:100 "~~~" => Complement.complement`
                                    // (`Init/Notation.lean`; `not` is `Bool.not`, exported).
                                    let prefix = [
                                        ("!", ["Bool", "not"]),
                                        ("~~~", ["Complement", "complement"]),
                                    ]
                                    .into_iter()
                                    .find(|(spelling, _)| {
                                        kind == &Name::str(
                                            Name::anonymous(),
                                            format!("term{spelling}_"),
                                        )
                                    });
                                    if let Some((spelling, constant)) = prefix {
                                        let parts =
                                            expect_node(syntax, kind, 2, "prefix operator")?;
                                        expect_atom(&parts[0], spelling, "prefix operator")?;
                                        let function =
                                            self.constant(&Name::from_components(constant))?;
                                        tasks.push(Task::Apply(
                                            function,
                                            Arguments::Plain(&parts[1..]),
                                            expected,
                                            false,
                                        ));
                                        continue;
                                    }
                                    // `postfix:max "⁻¹" => Inv.inv` (`Init/Prelude.lean`).
                                    if kind == &Name::str(Name::anonymous(), "term_⁻¹") {
                                        let parts = expect_node(syntax, kind, 2, "inverse")?;
                                        expect_atom(&parts[1], "⁻¹", "inverse postfix")?;
                                        let function =
                                            self.constant(&Name::from_components(["Inv", "inv"]))?;
                                        tasks.push(Task::Apply(
                                            function,
                                            Arguments::Plain(&parts[..1]),
                                            expected,
                                            false,
                                        ));
                                        continue;
                                    }
                                    // The ranges with an unbounded side, in namespace `Std`
                                    // (`Init/Data/Range/Polymorphic/PRange.lean`): `macro_rules`
                                    // makes `*...b` and `*...<b` `Rio.mk b`, `*...=b` `Ric.mk b`,
                                    // `a...*` `Rci.mk a`, `a<...*` `Roi.mk a` and `*...*` `Rii.mk`.
                                    let unbounded = [
                                        ("term*..._", "*...", "Rio", 1..2),
                                        ("term*...<_", "*...<", "Rio", 1..2),
                                        ("term*...=_", "*...=", "Ric", 1..2),
                                        ("term_...*", "...*", "Rci", 0..1),
                                        ("term_<...*", "<...*", "Roi", 0..1),
                                        ("term*...*", "*...*", "Rii", 1..1),
                                    ]
                                    .into_iter()
                                    .find(|(label, ..)| {
                                        kind == &Name::from_components(["Std", label])
                                    });
                                    if let Some((_, spelling, constant, operands)) = unbounded {
                                        let arity = if operands.is_empty() { 1 } else { 2 };
                                        let parts =
                                            expect_node(syntax, kind, arity, "unbounded range")?;
                                        let symbol =
                                            if operands.start == 0 { arity - 1 } else { 0 };
                                        expect_atom(&parts[symbol], spelling, "unbounded range")?;
                                        let function = self.constant(&Name::from_components([
                                            "Std", constant, "mk",
                                        ]))?;
                                        tasks.push(Task::Apply(
                                            function,
                                            Arguments::Plain(&parts[operands]),
                                            expected,
                                            false,
                                        ));
                                        continue;
                                    }
                                    if kind == &Name::str(Name::anonymous(), "term-_") {
                                        let parts =
                                            expect_node(syntax, kind, 2, "arithmetic negation")?;
                                        expect_atom(&parts[0], "-", "negation prefix")?;
                                        let function =
                                            self.constant(&Name::from_components(["Neg", "neg"]))?;
                                        tasks.push(Task::Apply(
                                            function,
                                            Arguments::Plain(&parts[1..]),
                                            expected,
                                            false,
                                        ));
                                        continue;
                                    }
                                    if kind == &parser_kind(&["Term", "app"]) {
                                        let parts = expect_node(syntax, kind, 2, "application")?;
                                        let arguments =
                                            expect_null_args(&parts[1], "application arguments")?;
                                        if arguments.is_empty() {
                                            return Err(failure(
                                                SourceInferenceError::ExpectedFunction,
                                            ));
                                        }
                                        let (head, explicit) =
                                            self.explicit_application_head(&parts[0])?;
                                        // A parenthesized head enters elabTerm, unlike a
                                        // bare identifier resolved by elabAppFnId. Preserve
                                        // that boundary when no explicit `@` was found.
                                        let head = if explicit { head } else { &parts[0] };
                                        tasks.push(Task::StartApplication(
                                            syntax, head, arguments, expected, explicit,
                                        ));
                                        continue;
                                    }
                                    // `f <| a` and `a |> f` are the application `f a`
                                    // (`Init/Notation.lean:522`). The pin's macros also flatten
                                    // `f x <| a` and `a |> f x` into `f x a`, which the macro pass
                                    // (`patterns.rs`, `expand_pipeline`) does before this driver;
                                    // one that reaches it unlowered is refused rather than read as
                                    // `(f x) a`.
                                    let pipeline = if kind == &Name::from_components(["term_<|_"]) {
                                        Some(("<|", 0, 2))
                                    } else if kind == &Name::from_components(["term_$__"]) {
                                        // `f $ a`, `<|`'s other spelling (`Init/Notation.lean:557`).
                                        Some(("$", 0, 2))
                                    } else if kind == &Name::from_components(["term_|>_"]) {
                                        Some(("|>", 2, 0))
                                    } else {
                                        None
                                    };
                                    if let Some((operator, function, argument)) = pipeline {
                                        let parts = expect_node(syntax, kind, 3, "pipeline")?;
                                        expect_atom(&parts[1], operator, "pipeline operator")?;
                                        if matches!(&parts[function], Syntax::Node { kind, .. }
                                        if kind == &parser_kind(&["Term", "app"]))
                                        {
                                            return Err(NatDefinitionElabError::UnexpectedSyntax {
                                                expected: "a pipeline whose function is not an application",
                                            });
                                        }
                                        let (head, explicit) =
                                            self.explicit_application_head(&parts[function])?;
                                        let head = if explicit { head } else { &parts[function] };
                                        tasks.push(Task::StartApplication(
                                            syntax,
                                            head,
                                            std::slice::from_ref(&parts[argument]),
                                            expected,
                                            explicit,
                                        ));
                                        continue;
                                    }
                                    if let Some(intrinsic) = bounded_infix_intrinsic(kind, true) {
                                        let parts = expect_node(syntax, kind, 3, "scalar infix")?;
                                        if !intrinsic.spelled_by(&parts[1]) {
                                            return Err(NatDefinitionElabError::UnexpectedSyntax {
                                                expected: "scalar operator",
                                            });
                                        }
                                        // `(a : α) × β a` is the pin's dependent pair
                                        // (`Init/NotationExtra.lean:93`, `Sigma`/`PSigma`), not
                                        // `Prod` of an ascription; `(Nat :) × Nat` has an empty
                                        // type slot and remains `Prod`.
                                        if matches!(intrinsic.spelling(), "×" | "×'")
                                            && matches!(&parts[0], Syntax::Node { kind, args, .. }
                                            if kind == &parser_kind(&["Term", "typeAscription"])
                                                && args.get(3).is_some_and(|slot| {
                                                    matches!(slot, Syntax::Node { args, .. } if !args.is_empty())
                                                }))
                                        {
                                            return Err(NatDefinitionElabError::UnexpectedSyntax {
                                                expected: "a product of types, not a dependent pair",
                                            });
                                        }
                                        let notation = match crate::instances::numeric::notation(
                                            intrinsic.spelling(),
                                        ) {
                                            Some((class, method))
                                                if self.has_numeric_class(class)? =>
                                            {
                                                Some(Name::from_components([class, method]))
                                            }
                                            _ => None,
                                        };
                                        // Plain `infix`/`infixl`/`infixr` notations elaborate as
                                        // ordinary applications so expected-type propagation and
                                        // `Attempt::Argument` postponement work identically to
                                        // `f a b` (e.g. `(fun ⟨a, h⟩ => …) <$> x` postpones its
                                        // pattern lambda until `x` constrains `?α`).
                                        let direct_application = match (&intrinsic, notation) {
                                            (
                                                BoundedInfixIntrinsic::Fixed { intrinsic, .. },
                                                None,
                                            ) => Some((intrinsic.clone(), &parts[0], &parts[2])),
                                            (BoundedInfixIntrinsic::Fixed { .. }, Some(name))
                                            | (BoundedInfixIntrinsic::ScalarBeq, Some(name)) => {
                                                Some((name, &parts[0], &parts[2]))
                                            }
                                            (
                                                BoundedInfixIntrinsic::Membership {
                                                    negated: false,
                                                },
                                                None,
                                            ) => Some((
                                                Name::from_components(["Membership", "mem"]),
                                                &parts[2],
                                                &parts[0],
                                            )),
                                            _ => None,
                                        };
                                        if let Some((name, first, second)) = direct_application {
                                            let function = self.constant(&name)?;
                                            tasks.push(Task::Apply(
                                                function,
                                                Arguments::Pair(first, second),
                                                expected,
                                                false,
                                            ));
                                            continue;
                                        }
                                        tasks.push(Task::Infix(intrinsic, expected));
                                        tasks.push(Task::Visit(&parts[2], None, true));
                                        tasks.push(Task::Visit(&parts[0], None, true));
                                        continue;
                                    }
                                }
                                let term = match self.atom(syntax, expected.as_ref()) {
                                    Ok(term) => term,
                                    Err(error) => {
                                        // Ordinary and dotted names with several resolutions
                                        // use the pin's `elabAtom` -> `elabAppAux` trials.
                                        if finish
                                            && let Some((name, candidates)) =
                                                overload::ambiguous_head(&error, syntax)
                                        {
                                            values.push(self.overloaded(
                                                syntax,
                                                None,
                                                &name,
                                                &candidates,
                                                expected.as_ref(),
                                                false,
                                            )?);
                                            continue;
                                        }
                                        // Argument and owning local checkpoints replay the
                                        // whole selected value, preserving tactic choices.
                                        // Other result delays use a closed placeholder.
                                        let blocker = self
                                            .notation_type_unavailable(&error, expected.as_ref())?;
                                        if !attempts
                                            .iter()
                                            .any(|attempt| matches!(attempt, Attempt::Argument(_)))
                                            && !local_inference_owns(
                                                self,
                                                &attempts,
                                                blocker.as_ref(),
                                            )?
                                            && let Some(term) = self.postpone_expected_notation(
                                                syntax,
                                                expected.as_ref(),
                                                finish,
                                                &error,
                                            )?
                                        {
                                            values.push(term);
                                            continue;
                                        }
                                        blocked_application = blocker;
                                        return Err(error);
                                    }
                                };
                                values.push(if finish {
                                    // Numerals in this bounded frontend are Nat terms,
                                    // not an excuse to bypass OfNat by coercing them.
                                    // An explicitly ascribed Nat can still be coerced.
                                    if matches!(
                                        term.value.node(),
                                        ExprNode::Lit {
                                            literal: Literal::Nat(_)
                                        }
                                    ) {
                                        if let Some(expected) = &expected {
                                            self.constrain_type(&term.type_, expected)?;
                                        }
                                        self.resolve_instances(false)?;
                                        term
                                    } else if matches!(syntax, Syntax::Ident { .. })
                                        || syntax.kind()
                                            == Some(&parser_kind(&["Term", "explicitUniv"]))
                                        || syntax.kind()
                                            == Some(&parser_kind(&["Term", "dotIdent"]))
                                    {
                                        self.finish_optional_term(term, expected.as_ref())?
                                    } else {
                                        self.finish_term(term, expected.as_ref())?
                                    }
                                } else {
                                    term
                                });
                            }
                            Task::Projection(field, at, arguments, expected, explicit, finish) => {
                                let receiver = values.pop().expect("receiver precedes projection");
                                if self.is_header_deferred_placeholder(&receiver.value) {
                                    values
                                        .push(self.header_deferred_placeholder(expected.as_ref())?);
                                    continue;
                                }
                                let from_ident = matches!(
                                    at,
                                    Syntax::Ident { val, .. } if !val.parent().is_anonymous()
                                );
                                // `x.f ..` has no arguments to process: `hasArgs` counts positional
                                // and named arguments only (vendored `Lean/Elab/App.lean:1850`), so a
                                // strict-implicit receiver is not instantiated before the lookup.
                                match self.resolve_field_path(
                                    receiver,
                                    &field,
                                    !arguments.iter().all(application::is_ellipsis),
                                    Some(at),
                                    from_ident,
                                )? {
                                    record_terms::FieldResolution::Blocked {
                                        receiver,
                                        path,
                                        at: blocked_at,
                                    } => {
                                        let term = self.postpone_field_application(
                                            receiver,
                                            &path,
                                            blocked_at.as_ref().unwrap_or(at),
                                            arguments,
                                            explicit,
                                            finish,
                                        )?;
                                        values.push(if finish {
                                            if explicit {
                                                self.finish_explicit_term(term, expected.as_ref())?
                                            } else {
                                                self.finish_optional_term(term, expected.as_ref())?
                                            }
                                        } else {
                                            term
                                        });
                                    }
                                    record_terms::FieldResolution::Value(term)
                                        if arguments.is_empty() =>
                                    {
                                        values.push(if finish {
                                            if explicit {
                                                self.finish_explicit_term(term, expected.as_ref())?
                                            } else {
                                                self.finish_optional_term(term, expected.as_ref())?
                                            }
                                        } else {
                                            term
                                        });
                                    }
                                    record_terms::FieldResolution::Value(term) => {
                                        values.push(term);
                                        tasks.push(Task::Function(arguments, expected, explicit));
                                    }
                                    record_terms::FieldResolution::Method {
                                        function,
                                        receiver,
                                        base,
                                    } => {
                                        tasks.push(Task::NamedNext(self.start_field_application(
                                            function, receiver, &base, arguments, expected,
                                            explicit,
                                        )?));
                                    }
                                }
                            }
                            Task::NomatchDiscriminant(remaining, mut terms, expected) => {
                                terms.push(values.pop().expect("empty match discriminant visit"));
                                if let Some((next, rest)) = remaining.split_first() {
                                    tasks.push(Task::NomatchDiscriminant(rest, terms, expected));
                                    tasks.push(Task::Visit(next, None, true));
                                } else {
                                    tasks.push(Task::Proof(
                                        self.start_empty_match(terms, expected)?,
                                    ));
                                }
                            }
                            Task::MatchMotive(parts, expected) => {
                                let motive = values.pop().expect("match motive visit");
                                self.sort_level(&motive)?;
                                let motive = self.whnf(&motive.value)?;
                                let ExprNode::ForallE { binder_type, .. } = motive.node() else {
                                    return Err(failure(SourceInferenceError::Match(
                                        matching::MatchError::InvalidMotive,
                                    )));
                                };
                                let domain = binder_type.clone();
                                let discriminant = parts.discriminant;
                                tasks.push(Task::MatchDiscriminant(parts, expected, Some(motive)));
                                tasks.push(Task::Visit(discriminant, Some(domain), true));
                            }
                            Task::MatchDiscriminant(parts, expected, explicit_motive) => {
                                let major = values.pop().expect("match discriminant visit");
                                if let Some(blocker) =
                                    self.postponed_field_type_blocker(&major.type_)?
                                    && match_receiver_is_owned(self, &attempts, &blocker)?
                                {
                                    blocked_application = Some(blocker);
                                    return Err(failure(SourceInferenceError::Match(
                                        matching::MatchError::ExpectedInductive,
                                    )));
                                }
                                if let Some(blocker) =
                                    self.unavailable_match_discriminant(&parts, &major.type_)?
                                    && match_receiver_is_owned(self, &attempts, &blocker)?
                                {
                                    // Replay the entire owning argument, before its
                                    // lambda locals opened. A placeholder scoped to
                                    // this match would escape when the lambda closes.
                                    blocked_application = Some(blocker);
                                    return Err(failure(SourceInferenceError::Match(
                                        matching::MatchError::ExpectedInductive,
                                    )));
                                }
                                tasks.push(
                                    match self.start_match(
                                        parts,
                                        major,
                                        expected,
                                        explicit_motive,
                                    )? {
                                        matching::MatchStart::Regular(state) => {
                                            Task::MatchNext(state)
                                        }
                                        matching::MatchStart::Refined(proof) => Task::Proof(proof),
                                        matching::MatchStart::Conditional(state) => {
                                            Task::ConditionalNext(state)
                                        }
                                    },
                                );
                            }
                            Task::MatchNext(mut state) => {
                                match self.next_match_branch(&mut state)? {
                                    matching::MatchStep::Branch {
                                        syntax,
                                        expected,
                                        binders,
                                    } => {
                                        tasks.push(Task::MatchBranch(state, binders));
                                        tasks.push(Task::Visit(syntax, Some(expected), true));
                                    }
                                    matching::MatchStep::NestedAnonymous {
                                        major,
                                        nested,
                                        generalizing,
                                        expected,
                                        binders,
                                    } => {
                                        tasks.push(Task::MatchBranch(state, binders));
                                        let nested_parts = matching::MatchParts::nested_anonymous(
                                            nested,
                                            generalizing,
                                        );
                                        tasks.push(
                                            match self.start_match(
                                                nested_parts,
                                                major,
                                                Some(expected),
                                                None,
                                            )? {
                                                matching::MatchStart::Regular(nested) => {
                                                    Task::MatchNext(nested)
                                                }
                                                matching::MatchStart::Refined(proof) => {
                                                    Task::Proof(proof)
                                                }
                                                matching::MatchStart::Conditional(nested) => {
                                                    Task::ConditionalNext(nested)
                                                }
                                            },
                                        );
                                    }
                                    matching::MatchStep::Complete(term) => values.push(term),
                                }
                            }
                            Task::MatchBranch(mut state, binders) => {
                                let branch = values.pop().expect("match branch visit");
                                self.accept_match_branch(&mut state, binders, branch)?;
                                tasks.push(Task::MatchNext(state));
                            }
                            Task::ConditionalNext(mut state) => {
                                match self.next_conditional_branch(&mut state)? {
                                    matching::ConditionalStep::Branch { syntax, expected } => {
                                        tasks.push(Task::ConditionalBranch(state));
                                        tasks.push(Task::Visit(syntax, Some(expected), true));
                                    }
                                    matching::ConditionalStep::Complete(term) => values.push(term),
                                }
                            }
                            Task::ConditionalBranch(mut state) => {
                                let branch = values.pop().expect("conditional branch visit");
                                self.accept_conditional_branch(&mut state, branch)?;
                                tasks.push(Task::ConditionalNext(state));
                            }
                            Task::Noindex => {
                                let mut term = values.pop().expect("no_index term visit");
                                let mut data = KVMap::new();
                                data.insert(
                                    Name::from_components(["noindex"]),
                                    fln_core::options::DataValue::OfBool(true),
                                );
                                term.value = Expr::mdata(data, term.value);
                                values.push(term);
                            }
                            Task::Borrowed => {
                                let mut term = values.pop().expect("borrowed term visit");
                                let mut data = KVMap::new();
                                data.insert(
                                    Name::from_components(["borrowed"]),
                                    fln_core::options::DataValue::OfBool(true),
                                );
                                term.value = Expr::mdata(data, term.value);
                                values.push(term);
                            }
                            Task::Ascription(syntax, expected, show) => {
                                let type_ = values.pop().expect("ascription type visit");
                                self.sort_level(&type_)?;
                                if show && let Some(expected) = &expected {
                                    self.constrain_result_hint(&type_.value, expected)?;
                                    self.show_result_hint(&type_.value, expected)?;
                                }
                                tasks.push(Task::AscribedValue(
                                    type_.value.clone(),
                                    expected,
                                    show,
                                ));
                                tasks.push(Task::Visit(syntax, Some(type_.value), true));
                            }
                            Task::Coerced(expected) => {
                                let term = values.pop().expect("coerced term visit");
                                // The pin postpones `↑e` while its expected type is unknown. When it
                                // is finally run with the type still a metavariable, the value only
                                // unifies with it: `def up (n : Nat) := ↑n` is `n`, of type `Nat`,
                                // and `#check ↑(3 : Nat)` prints `3 : Nat` (pinned v4.32.0). An
                                // operator's `↑` leaf waits for the type the others give it
                                // (`operators::postponed_leaf`).
                                values.push(self.finish_term(term, expected.as_ref())?);
                            }
                            Task::AscribedValue(annotation, expected, show) => {
                                let term =
                                    values.pop().expect("ascribed term follows its annotation");
                                // Pinned `elabTypeAscription` (`Lean/Elab/BuiltinNotation.lean:133-146`)
                                // elaborates `(e : T)` without wrapping in an identity `let`, whereas
                                // `show T from e` (`BuiltinNotation.lean`, `elabShow`) emits
                                // `have this : T := e; this`. Drop the wrapper for `(e : T)` once
                                // `term.type_` is verified equal to `annotation`; retain it when
                                // unverified or mismatched so K1 still checks the written annotation
                                // even if the surrounding program ignores the value.
                                let verified_ascription = if show {
                                    false
                                } else {
                                    let actual = self.instantiate(&term.type_)?;
                                    let target = self.instantiate(&annotation)?;
                                    actual == target
                                        || (!actual.has_expr_mvar()
                                            && !target.has_expr_mvar()
                                            && !actual.has_level_mvar()
                                            && !target.has_level_mvar()
                                            && self.coercion_eq(&actual, &target)?)
                                };
                                let ascribed = if verified_ascription {
                                    Typed {
                                        value: term.value,
                                        type_: term.type_,
                                    }
                                } else {
                                    Typed {
                                        value: Expr::let_e(
                                            if show {
                                                Name::from_components(["this"])
                                            } else {
                                                Name::anonymous()
                                            },
                                            annotation.clone(),
                                            term.value,
                                            Expr::bvar(0)
                                                .expect("fixed ascription identity binder"),
                                            show,
                                        ),
                                        // `show` pins the structural result type, not merely
                                        // a definitionally equal inferred type. Rewriters
                                        // consume precisely the equation the user wrote.
                                        type_: if show { annotation } else { term.type_ },
                                    }
                                };
                                // Coerce outside the assertion: its inner annotation
                                // must remain checked even if a conversion discards it.
                                values.push(self.finish_term(ascribed, expected.as_ref())?);
                            }
                            Task::EmptyAscription(inner_syntax, expected, mut saved_goals) => {
                                let term = values.pop().expect("empty ascription term visit");
                                let result = (|| -> Result<Typed, NatDefinitionElabError> {
                                    let (_, explicit) =
                                        self.explicit_application_head(inner_syntax)?;
                                    let term = if explicit {
                                        term
                                    } else {
                                        self.insert_implicits(
                                            term,
                                            ImplicitInsertion::ApplicationEnd,
                                        )?
                                    };
                                    self.resolve_instances_with_defaults()?;
                                    self.resolve_instances(true)?;
                                    self.flush(false)?;
                                    Ok(Typed {
                                        value: self.instantiate(&term.value)?,
                                        type_: self.instantiate(&term.type_)?,
                                    })
                                })();
                                saved_goals.extend(std::mem::take(&mut self.instance_goals));
                                self.instance_goals = saved_goals;
                                let term = result?;
                                values.push(self.finish_term(term, expected.as_ref())?);
                            }
                            Task::RecordType(parts, expected) => {
                                let type_ = values.pop().expect("record type visit");
                                self.sort_level(&type_)?;
                                if let Some(expected) = expected {
                                    self.constrain_type(&type_.value, &expected)?;
                                }
                                tasks.push(Task::RecordPrepare(
                                    parts,
                                    Some(type_.value),
                                    Vec::new(),
                                ));
                            }
                            Task::RecordPrepare(parts, expected, sources) => {
                                if let Some(syntax) = parts.sources.get(sources.len()).copied() {
                                    tasks.push(Task::RecordSource(parts, expected, sources));
                                    tasks.push(Task::Visit(syntax, None, true));
                                } else {
                                    // The pin postpones an update before choosing its
                                    // source structure when a later argument can supply
                                    // the expected type. Retain the owning argument's
                                    // transaction; an inferred declaration without that
                                    // owner can infer its record directly from a source.
                                    if !sources.is_empty()
                                        && let Some(expected) = &expected
                                        && let Some(id) =
                                            self.application_type_unavailable(expected)?
                                    {
                                        let problem = failure(SourceInferenceError::RecordTerm(
                                            record_terms::RecordTermError::ExpectedRecordType,
                                        ));
                                        let blockers = [postponed::Blocker {
                                            id,
                                            problem: problem.clone(),
                                        }];
                                        for (index, attempt) in attempts.iter().enumerate().rev() {
                                            self.tick()?;
                                            if let Attempt::Argument(checkpoint) = attempt
                                                && let Some(owner) =
                                                    checkpoint.owned_blocker(self, &blockers)?
                                            {
                                                blocked_application = Some(owner.id);
                                                containing_argument = Some(index);
                                                return Err(problem);
                                            }
                                        }
                                    }
                                    let record_expected = expected.clone();
                                    if parts.is_empty_braces()
                                        && let Some(type_) = &record_expected
                                        && let Some(choice) = self.begin_empty_braces(
                                            type_,
                                            tasks.len(),
                                            values.len(),
                                        )?
                                    {
                                        tasks.push(Task::EmptyBracesComplete(attempts.len()));
                                        attempts.push(Attempt::EmptyBraces(
                                            Box::new(choice),
                                            pending.clone(),
                                        ));
                                    }
                                    match self.start_record(parts, expected, sources) {
                                        Ok(record) => {
                                            tasks.push(Task::RecordNext(Box::new(record)))
                                        }
                                        Err(problem) => {
                                            blocked_application = self.notation_type_unavailable(
                                                &problem,
                                                record_expected.as_ref(),
                                            )?;
                                            return Err(problem);
                                        }
                                    }
                                }
                            }
                            Task::EmptyBracesComplete(index) => {
                                if index + 1 != attempts.len() {
                                    return Err(failure(SourceInferenceError::Scope));
                                }
                                let Some(Attempt::EmptyBraces(choice, _)) = attempts.pop() else {
                                    return Err(failure(SourceInferenceError::Scope));
                                };
                                if choice.tasks != tasks.len() || choice.values + 1 != values.len()
                                {
                                    return Err(failure(SourceInferenceError::Scope));
                                }
                            }
                            Task::RecordSource(parts, expected, mut sources) => {
                                let source = values.pop().expect("record update source visit");
                                let source = self
                                    .insert_implicits(source, ImplicitInsertion::FieldReceiver)?;
                                sources.push(source);
                                tasks.push(Task::RecordPrepare(parts, expected, sources));
                            }
                            Task::RecordNext(mut state) => {
                                match self.next_record_field(&mut state)? {
                                    record_terms::RecordStep::Field {
                                        syntax,
                                        domain,
                                        target,
                                    } => {
                                        tasks.push(Task::RecordField(state, target));
                                        tasks.push(Task::Visit(syntax, Some(domain), true));
                                    }
                                    record_terms::RecordStep::Copy { value, target } => {
                                        self.accept_record_field(&mut state, &target, value)?;
                                        tasks.push(Task::RecordNext(state));
                                    }
                                    record_terms::RecordStep::Nested {
                                        parts,
                                        domain,
                                        sources,
                                        target,
                                    } => {
                                        tasks.push(Task::RecordField(state, target));
                                        tasks.push(Task::RecordPrepare(
                                            parts,
                                            Some(domain),
                                            sources,
                                        ));
                                    }
                                    record_terms::RecordStep::Complete(term) => {
                                        if state.empty_braces()
                                            && self.empty_braces_ambiguous(&term.type_)?
                                        {
                                            return Err(failure(
                                                SourceInferenceError::AmbiguousEmptyBraces,
                                            ));
                                        }
                                        values.push(term)
                                    }
                                    record_terms::RecordStep::Continue => {
                                        tasks.push(Task::RecordNext(state))
                                    }
                                }
                            }
                            Task::RecordField(mut state, target) => {
                                let value = values.pop().expect("record field visit");
                                self.accept_record_field(&mut state, &target, value)?;
                                tasks.push(Task::RecordNext(state));
                            }
                            Task::ChangeTarget(mut proof, goal, locations) => {
                                let annotation = values.pop().expect("change target visit");
                                self.change_proof_goal(&mut proof, goal, annotation, locations)?;
                                tasks.push(Task::Proof(proof));
                            }
                            Task::Proof(proof) => return Ok(Step::AdvanceProof(proof)),
                            Task::ProofAdvanced(mut proof, action) => match *action {
                                tactics::ProofAction::AuxLemma { goal, body } => {
                                    let child = self.start_auxiliary_proof(&goal, body)?;
                                    tasks.push(Task::AuxiliaryProof(proof, goal));
                                    tasks.push(Task::Proof(child));
                                }
                                tactics::ProofAction::Change {
                                    goal,
                                    target,
                                    locations,
                                } => {
                                    self.txn.lctx = goal.lctx.clone();
                                    tasks.push(Task::ChangeTarget(proof, goal, locations));
                                    tasks.push(Task::Visit(
                                        target,
                                        Some(self.type_expected()?),
                                        true,
                                    ));
                                }
                                tactics::ProofAction::Simpa { goal, args, using } => {
                                    self.txn.lctx = goal.lctx.clone();
                                    // Mirror `Lean/Elab/Tactic/Simpa.lean:97` (`elabTerm stx none
                                    // (mayPostpone := true)`): give expected-type notation such as
                                    // `⟨_, h'⟩` a fresh type hole so it postpones until `simpa`
                                    // simplifies the goal and unifies it with the evidence type.
                                    let mut cursor = using;
                                    while let Syntax::Node { kind, args, .. } = cursor
                                        && kind == &parser_kind(&["Term", "paren"])
                                        && args.len() == 3
                                    {
                                        cursor = &args[1];
                                    }
                                    let needs_expected = matches!(
                                        cursor.kind(),
                                        Some(k) if k == &parser_kind(&["Term", "anonymousCtor"])
                                            || k == &parser_kind(&["Term", "structInst"])
                                            || k == &parser_kind(&["Term", "hole"])
                                            || k == &parser_kind(&["Term", "dotIdent"])
                                    );
                                    let expected = if needs_expected {
                                        let u = self.level()?;
                                        Some(self.hole(Expr::sort(u))?)
                                    } else {
                                        None
                                    };
                                    let saved_postpone = self.postpone_simpa_tactics;
                                    let saved_postpone_lctx = self.postpone_simpa_lctx_len;
                                    let saved_tactic_base =
                                        self.postponed_tactic_base_lctx.replace(goal.lctx.len());
                                    let tactic_start = self.postponed_tactics.len();
                                    self.postpone_simpa_tactics += 1;
                                    self.postpone_simpa_lctx_len = Some(goal.lctx.len());
                                    tasks.push(Task::SimpaTerm(
                                        proof,
                                        goal,
                                        args,
                                        saved_postpone,
                                        saved_postpone_lctx,
                                        tactic_start,
                                        saved_tactic_base,
                                    ));
                                    tasks.push(Task::Visit(using, expected, true));
                                }
                                tactics::ProofAction::Eliminate {
                                    goal,
                                    args,
                                    induction,
                                    targets,
                                } => {
                                    self.txn.lctx = goal.lctx.clone();
                                    let equations: Vec<Option<Name>> =
                                        targets.iter().map(|(eq, _)| eq.clone()).collect();
                                    tasks.push(Task::ProofEliminate(
                                        proof,
                                        goal,
                                        args,
                                        induction,
                                        equations,
                                        values.len(),
                                    ));
                                    for (_, expression) in targets.into_iter().rev() {
                                        tasks.push(Task::Visit(expression, None, true));
                                    }
                                }
                                tactics::ProofAction::Cases {
                                    goal,
                                    name,
                                    proposition,
                                    branches,
                                } => {
                                    self.txn.lctx = goal.lctx.clone();
                                    tasks.push(Task::ProofCases(proof, goal, name, branches));
                                    tasks.push(Task::Visit(
                                        proposition,
                                        Some(Expr::sort(Level::zero())),
                                        true,
                                    ));
                                }
                                tactics::ProofAction::Attempt(spec) => {
                                    let mut checkpoint = tactics::backtrack::Checkpoint::new(
                                        self,
                                        &proof,
                                        spec,
                                        tasks.len(),
                                        values.len(),
                                    );
                                    let branch = checkpoint.begin(self, attempts.len())?;
                                    attempts.push(Attempt::Proof(
                                        Box::new(checkpoint),
                                        pending.clone(),
                                    ));
                                    tasks.push(Task::Proof(branch));
                                }
                                tactics::ProofAction::AttemptComplete(index) => {
                                    if index + 1 != attempts.len() {
                                        return Err(failure(SourceInferenceError::Scope));
                                    }
                                    let Some(Attempt::Proof(checkpoint, _)) = attempts.pop() else {
                                        return Err(failure(SourceInferenceError::Scope));
                                    };
                                    if checkpoint.tasks != tasks.len()
                                        || checkpoint.values != values.len()
                                    {
                                        return Err(failure(SourceInferenceError::Scope));
                                    }
                                    if checkpoint.inverted() {
                                        // `fail_if_success t` and `t` succeeded: undo it and fail, to
                                        // the enclosing attempt (whose own checkpoint restores it).
                                        tasks.truncate(checkpoint.tasks);
                                        values.truncate(checkpoint.values);
                                        checkpoint.restore(self);
                                        return Err(failure(SourceInferenceError::Tactic(
                                            tactics::TacticError::FailIfSuccessSucceeded,
                                        )));
                                    }
                                    checkpoint.finish(self, &mut proof)?;
                                    if let Some(mut next) = checkpoint.next_iteration(self, &proof)
                                    {
                                        proof = next.begin(self, attempts.len())?;
                                        attempts
                                            .push(Attempt::Proof(Box::new(next), pending.clone()));
                                    }
                                    tasks.push(Task::Proof(proof));
                                }
                                tactics::ProofAction::Refine {
                                    syntax,
                                    goal,
                                    placeholders,
                                } => {
                                    self.txn.lctx = goal.lctx.clone();
                                    let expected = goal.target.clone();
                                    let depth = if placeholders {
                                        self.begin_placeholder_refinement()
                                    } else {
                                        self.begin_refinement()
                                    };
                                    let no_implicit_lambda = goal.no_implicit_lambda;
                                    let saved_tactic_base =
                                        self.postponed_tactic_base_lctx.replace(goal.lctx.len());
                                    tasks.push(Task::RefineTerm(
                                        proof,
                                        goal,
                                        depth,
                                        saved_tactic_base,
                                    ));
                                    tasks.push(if no_implicit_lambda {
                                        Task::VisitWithoutImplicitLambda(
                                            syntax,
                                            Some(expected),
                                            true,
                                        )
                                    } else {
                                        Task::Visit(syntax, Some(expected), true)
                                    });
                                }
                                tactics::ProofAction::Binding {
                                    goal,
                                    binding,
                                    annotation,
                                    value,
                                } => {
                                    self.txn.lctx = goal.lctx.clone();
                                    if let Some(annotation) = annotation {
                                        tasks.push(Task::ProofBindingType(
                                            proof, goal, binding, value,
                                        ));
                                        tasks.push(Task::Visit(
                                            annotation,
                                            Some(self.type_expected()?),
                                            true,
                                        ));
                                    } else {
                                        let tactic_start = self.postponed_tactics.len();
                                        let saved_tactic_base = self
                                            .postponed_tactic_base_lctx
                                            .replace(goal.lctx.len());
                                        tasks.push(Task::ProofBindingValue(
                                            proof,
                                            goal,
                                            binding,
                                            None,
                                            tactic_start,
                                            saved_tactic_base,
                                        ));
                                        // The pin elaborates `have h := e` as `have h : _ := e`, so
                                        // the implicit arguments of a bare name become holes that
                                        // this tactic must close; without an expected type a name
                                        // keeps its closed telescope here.
                                        let value_expected = if value.kind()
                                            == Some(&parser_kind(&["Term", "byTactic"]))
                                            || value.kind()
                                                == Some(&parser_kind(&["Term", "byTactic'"]))
                                            || self.is_bare_name(value)?
                                        {
                                            let sort = self.type_expected()?;
                                            Some(self.hole(sort)?)
                                        } else {
                                            None
                                        };
                                        tasks.push(Task::Visit(value, value_expected, true));
                                    }
                                }
                                tactics::ProofAction::Specialize { goal, term } => {
                                    self.txn.lctx = goal.lctx.clone();
                                    tasks.push(Task::ProofSpecialize(proof, goal));
                                    tasks.push(Task::Visit(term, None, true));
                                }
                                tactics::ProofAction::Generalize {
                                    goal,
                                    arguments,
                                    hypotheses,
                                } => {
                                    self.txn.lctx = goal.lctx.clone();
                                    let names = arguments
                                        .iter()
                                        .map(|(name, eq, _)| (name.clone(), eq.clone()))
                                        .collect();
                                    tasks.push(Task::ProofGeneralize(
                                        proof,
                                        goal,
                                        names,
                                        hypotheses,
                                        values.len(),
                                    ));
                                    for (_, _, expression) in arguments.into_iter().rev() {
                                        tasks.push(Task::Visit(expression, None, true));
                                    }
                                }
                                tactics::ProofAction::Rewrite {
                                    goal,
                                    rule,
                                    remaining,
                                    close,
                                } => {
                                    self.txn.lctx = goal.lctx.clone();
                                    if let Some((declaration, equations)) =
                                        self.rewrite_rule_equations(rule.syntax)?
                                    {
                                        self.rewrite_with_equations(
                                            &mut proof,
                                            goal,
                                            &declaration,
                                            &equations,
                                            rule.reverse,
                                            &rule.occs,
                                            remaining,
                                            close,
                                        )?;
                                        tasks.push(Task::Proof(proof));
                                    } else {
                                        let depth = self.begin_refinement();
                                        tasks.push(Task::RewriteTerm(
                                            proof,
                                            goal,
                                            rule.reverse,
                                            rule.occs,
                                            remaining,
                                            close,
                                            depth,
                                        ));
                                        tasks.push(Task::Visit(rule.syntax, None, true));
                                    }
                                }
                                tactics::ProofAction::MatchTerm {
                                    syntax,
                                    goal,
                                    source,
                                } => {
                                    self.txn.lctx = source.as_ref().map_or_else(
                                        || goal.lctx.clone(),
                                        |source| source.lctx.clone(),
                                    );
                                    let mut expected = self.instantiate(
                                        source
                                            .as_ref()
                                            .map_or(&goal.target, |source| &source.target),
                                    )?;
                                    let mut head = &expected;
                                    while let ExprNode::App { f, .. } = head.node() {
                                        self.tick()?;
                                        head = f;
                                    }
                                    if matches!(head.node(), ExprNode::MVar { .. }) {
                                        // The pin gives an unresolved match result a fresh
                                        // branch-local type proxy (`elabMatchAltView`). Relate
                                        // it before visiting the body so numeric elaboration
                                        // does not compare sibling scopes directly. Preserve
                                        // the original sort and the final branch comparison.
                                        let sort =
                                            self.known_type(&expected)?.ok_or_else(|| {
                                                failure(SourceInferenceError::ExpectedType)
                                            })?;
                                        let proxy = self.hole(sort)?;
                                        self.constrain(&proxy, &expected)?;
                                        expected = proxy;
                                    }
                                    let check = self.begin_application_typing(syntax, &expected)?;
                                    let tactic_start = self.postponed_tactics.len();
                                    let saved_tactic_base = self
                                        .postponed_tactic_base_lctx
                                        .replace(self.txn.lctx.len());
                                    tasks.push(Task::MatchTerm(
                                        proof,
                                        goal,
                                        source,
                                        tactic_start,
                                        saved_tactic_base,
                                    ));
                                    if let Some(check) = check {
                                        tasks.push(Task::ApplicationTyping(syntax, check));
                                    }
                                    tasks.push(Task::Visit(syntax, Some(expected), true));
                                }
                                tactics::ProofAction::Term {
                                    syntax,
                                    goal,
                                    apply,
                                } => {
                                    let expected = if apply {
                                        None
                                    } else {
                                        Some(goal.target.clone())
                                    };
                                    self.txn.lctx = goal.lctx.clone();
                                    // `exact e` elaborates `e` against the goal, as a definition
                                    // body against its type (`pattern_typing`, R1).
                                    let check = expected
                                        .as_ref()
                                        .map(|target| self.begin_application_typing(syntax, target))
                                        .transpose()?
                                        .flatten();
                                    // Written arguments can insert implicit dictionaries
                                    // before apply starts opening the remaining telescope.
                                    let instance_start = apply.then_some(self.instance_goals.len());
                                    let refinement_depth = Some(self.begin_refinement());
                                    let no_implicit_lambda = goal.no_implicit_lambda;
                                    let saved_tactic_base =
                                        self.postponed_tactic_base_lctx.replace(goal.lctx.len());
                                    tasks.push(Task::ProofTerm(
                                        proof,
                                        goal,
                                        instance_start,
                                        refinement_depth,
                                        saved_tactic_base,
                                    ));
                                    if let Some(check) = check {
                                        tasks.push(Task::ApplicationTyping(syntax, check));
                                    }
                                    // Mirror `elabTermForApply` (`Lean/Elab/Tactic/ElabTerm.lean:265-270`):
                                    // a bare resolved identifier in `apply f` bypasses implicit,
                                    // `optParam`, and `autoParam` elaboration so `MVarId.apply`
                                    // opens its telescope and turns unresolved premises into
                                    // named subgoals (e.g. `apply IsLinearOrder.of_le`).
                                    let apply_bare_ident = apply
                                        && match syntax {
                                            Syntax::Ident { val, .. } => {
                                                self.txn.lctx.find_by_user_name(val).is_some()
                                                    || matches!(
                                                        self.resolve_source_candidates(val)?,
                                                        Ok(Some(_))
                                                    )
                                            }
                                            _ => false,
                                        };
                                    tasks.push(if apply_bare_ident {
                                        Task::StartApplication(syntax, syntax, &[], None, true)
                                    } else if no_implicit_lambda && expected.is_some() {
                                        Task::VisitWithoutImplicitLambda(syntax, expected, true)
                                    } else {
                                        Task::Visit(syntax, expected, true)
                                    });
                                }
                                tactics::ProofAction::Complete(term) => values.push(term),
                                tactics::ProofAction::OwnedComplete(result) => {
                                    if !tasks.is_empty()
                                        || !values.is_empty()
                                        || !attempts.is_empty()
                                    {
                                        return Err(failure(SourceInferenceError::Scope));
                                    }
                                    tactic_result = Some(result);
                                }
                            },
                            Task::AuxiliaryProof(proof, goal) => {
                                let term = values.pop().expect("completed auxiliary proof");
                                self.finish_auxiliary_proof(goal, term)?;
                                tasks.push(Task::Proof(proof));
                            }
                            Task::SimpaTerm(
                                mut proof,
                                goal,
                                args,
                                saved_postpone,
                                saved_postpone_lctx,
                                tactic_start,
                                saved_tactic_base,
                            ) => {
                                self.postpone_simpa_tactics = saved_postpone;
                                self.postpone_simpa_lctx_len = saved_postpone_lctx;
                                self.postponed_tactic_base_lctx = saved_tactic_base;
                                let term = values.pop().expect("simpa evidence visit");
                                if let Some(blocker) = self.postponed_field_blocker_in(&[
                                    &term.value,
                                    &term.type_,
                                    &goal.target,
                                ])? && match_receiver_is_owned(self, &attempts, &blocker)?
                                {
                                    blocked_application = Some(blocker);
                                    return Err(failure(SourceInferenceError::UnresolvedHoles {
                                        count: 1,
                                    }));
                                }
                                self.simpa_proof_term(
                                    &mut proof,
                                    goal,
                                    args,
                                    Some(term),
                                    tactic_start,
                                )?;
                                tasks.push(Task::Proof(proof));
                            }
                            Task::ProofEliminate(
                                mut proof,
                                goal,
                                args,
                                induction,
                                equations,
                                start,
                            ) => {
                                let terms = values.split_off(start);
                                assert_eq!(
                                    equations.len(),
                                    terms.len(),
                                    "elimination target visits"
                                );
                                let targets = equations.into_iter().zip(terms).collect();
                                self.eliminate_proof_terms(
                                    &mut proof, goal, args, induction, targets,
                                )?;
                                tasks.push(Task::Proof(proof));
                            }
                            Task::ProofCases(mut proof, goal, name, branches) => {
                                let proposition = values.pop().expect("case proposition visit");
                                self.split_decision_goal_with_branches(
                                    &mut proof,
                                    goal,
                                    name,
                                    proposition,
                                    branches,
                                )?;
                                tasks.push(Task::Proof(proof));
                            }
                            Task::ProofGeneralize(mut proof, goal, names, hypotheses, start) => {
                                let terms = values.split_off(start);
                                assert_eq!(
                                    names.len(),
                                    terms.len(),
                                    "generalized expression visits"
                                );
                                let targets = names
                                    .into_iter()
                                    .zip(terms)
                                    .map(|((name, eq), term)| (name, eq, term))
                                    .collect();
                                self.generalize_proof_terms(&mut proof, goal, targets, hypotheses)?;
                                tasks.push(Task::Proof(proof));
                            }
                            Task::ProofBindingType(proof, goal, binding, value) => {
                                let annotation =
                                    values.pop().expect("local proof annotation visit");
                                self.sort_level(&annotation)?;
                                self.resolve_instances(false)?;
                                self.resume_postponed_eliminators(false)?;
                                self.flush(false)?;
                                let mut annotation_value = self.instantiate(&annotation.value)?;
                                // A local binding forces its proof before the next tactic. Give a
                                // direct by-block the same defaults as start_proof here, so a
                                // numeral in its annotation does not recursively re-enter term
                                // elaboration at each nested have. Other terms can still constrain
                                // the annotation, and genuinely open goals still defer.
                                if annotation_value.has_expr_mvar()
                                    && (value.kind() == Some(&parser_kind(&["Term", "byTactic"]))
                                        || value.kind()
                                            == Some(&parser_kind(&["Term", "byTactic'"])))
                                {
                                    self.resolve_instances_with_defaults()?;
                                    annotation_value = self.instantiate(&annotation_value)?;
                                }
                                let tactic_start = self.postponed_tactics.len();
                                let saved_tactic_base =
                                    self.postponed_tactic_base_lctx.replace(goal.lctx.len());
                                tasks.push(Task::ProofBindingValue(
                                    proof,
                                    goal,
                                    binding,
                                    Some(annotation_value.clone()),
                                    tactic_start,
                                    saved_tactic_base,
                                ));
                                tasks.push(Task::Visit(value, Some(annotation_value), true));
                            }
                            Task::ProofBindingValue(
                                mut proof,
                                goal,
                                binding,
                                annotation,
                                tactic_start,
                                saved_tactic_base,
                            ) => {
                                self.postponed_tactic_base_lctx = saved_tactic_base;
                                let mut value = values.pop().expect("local proof value visit");
                                if let Some(annotation) = annotation {
                                    value.type_ = annotation;
                                }
                                if self.postponed_tactics.len() > tactic_start {
                                    self.txn.lctx = goal.lctx.clone();
                                    self.resolve_instances(false)?;
                                    self.flush(false)?;
                                    if self.resume_postponed_tactics_from(tactic_start, true)? {
                                        self.resolve_instances(false)?;
                                        self.flush(false)?;
                                    }
                                    value.value = self.instantiate(&value.value)?;
                                    value.type_ = self.instantiate(&value.type_)?;
                                }
                                self.bind_proof_value(&mut proof, goal, binding, value)?;
                                tasks.push(Task::Proof(proof));
                            }
                            Task::ProofSpecialize(mut proof, goal) => {
                                let term = values.pop().expect("specialized term visit");
                                self.specialize_proof_term(&mut proof, goal, term)?;
                                tasks.push(Task::Proof(proof));
                            }
                            Task::RewriteTerm(
                                mut proof,
                                goal,
                                reverse,
                                occs,
                                remaining,
                                close,
                                depth,
                            ) => {
                                let term = values.pop().expect("rewrite rule visit");
                                self.rewrite_proof_term(
                                    &mut proof,
                                    goal,
                                    term,
                                    reverse,
                                    &occs,
                                    remaining,
                                    close,
                                    Some(depth),
                                )?;
                                tasks.push(Task::Proof(proof));
                            }
                            Task::RefineTerm(mut proof, goal, depth, saved_tactic_base) => {
                                self.postponed_tactic_base_lctx = saved_tactic_base;
                                let term = values.pop().expect("refinement term visit");
                                self.finish_refinement(&mut proof, goal, term, depth)?;
                                tasks.push(Task::Proof(proof));
                            }
                            Task::MatchTerm(
                                proof,
                                goal,
                                source,
                                tactic_start,
                                saved_tactic_base,
                            ) => {
                                self.postponed_tactic_base_lctx = saved_tactic_base;
                                let term = values.pop().expect("match branch term visit");
                                let term = match source {
                                    Some(source) => {
                                        self.finish_source_match_branch(source, term)?
                                    }
                                    None => term,
                                };
                                self.txn.lctx = goal.lctx.clone();
                                self.resolve_instances(false)?;
                                self.flush(false)?;
                                self.ensure_tactic_term_type(&term.type_, &goal.target)?;
                                if self.resume_postponed_tactics_from(tactic_start, true)? {
                                    self.resolve_instances(false)?;
                                    self.flush(false)?;
                                }
                                // Holes were registered in the enclosing refine/exact
                                // frame. Close this branch's telescope, then let that
                                // owner decide whether its remaining goals may escape.
                                self.close_proof_goal(goal, term.value)?;
                                tasks.push(Task::Proof(proof));
                            }
                            Task::ProofTerm(
                                mut proof,
                                goal,
                                instance_start,
                                refinement_depth,
                                saved_tactic_base,
                            ) => {
                                self.postponed_tactic_base_lctx = saved_tactic_base;
                                let term = values.pop().expect("tactic term visit");
                                if let Some(instance_start) = instance_start {
                                    self.apply_proof_term_with_refinement(
                                        &mut proof,
                                        goal,
                                        term,
                                        instance_start,
                                        refinement_depth.expect("apply refinement frame"),
                                    )?;
                                } else {
                                    self.finish_exact_refinement(
                                        &goal,
                                        &term,
                                        refinement_depth.expect("exact refinement frame"),
                                    )?;
                                    // A speculative `exact` must not select an alternative
                                    // merely because its implicit arguments deferred. On
                                    // a fixed goal, validate its candidate before dropping
                                    // the checkpoint so a bad `exact rfl` can fall back.
                                    let target = self.instantiate(&goal.target)?;
                                    if self.attempt_depth != 0
                                        && self.postponed_application_errors.is_empty()
                                        && !target.has_expr_mvar()
                                        && !target.has_level_mvar()
                                    {
                                        let check = self.hole(target)?;
                                        let value = self.instantiate(&term.value)?;
                                        let mut budget = UnificationBudget::new(self.kernel);
                                        budget.transparency =
                                            UnificationTransparency::SafeDefinitions;
                                        let report = self
                                            .txn
                                            .unify(&check, &value, budget)
                                            .map_err(|reason| {
                                                failure(SourceInferenceError::Unification(
                                                    Box::new(reason),
                                                ))
                                            })?;
                                        assert!(report.awakened.is_empty(), "private source queue");
                                    }
                                    self.close_proof_goal(goal, term.value)?;
                                }
                                tasks.push(Task::Proof(proof));
                            }
                            Task::StartApplication(syntax, head, arguments, expected, explicit) => {
                                if let Some(alternatives) = overload::syntax_alternatives(head) {
                                    // Each reading must see the entire application:
                                    // its arguments and expected result can distinguish
                                    // functions that are ambiguous in isolation.
                                    return Ok(Step::SyntaxChoice {
                                        alternatives,
                                        arguments: Some(arguments),
                                        expected,
                                        explicit,
                                    });
                                }
                                // Quotation metadata fixes the head's declaration
                                // candidates at its definition site. Resolve it
                                // before field notation's textual namespace lookup,
                                // and try the complete application for each overload.
                                if overload::has_preresolved_head(head) {
                                    self.observe_completion(head)?;
                                    match self.atom(head, None) {
                                        Ok(function) => {
                                            values.push(function);
                                            tasks.push(Task::Function(
                                                arguments, expected, explicit,
                                            ));
                                            if self.observes_term(head) {
                                                tasks.push(Task::Observe(
                                                    head,
                                                    self.txn.lctx.clone(),
                                                ));
                                            }
                                        }
                                        Err(error) => {
                                            if let Some((name, candidates)) =
                                                overload::ambiguous_head(&error, head)
                                            {
                                                values.push(self.overloaded(
                                                    head,
                                                    Some(arguments),
                                                    &name,
                                                    &candidates,
                                                    expected.as_ref(),
                                                    explicit,
                                                )?);
                                            } else {
                                                return Err(error);
                                            }
                                        }
                                    }
                                    continue;
                                }
                                let receiver = match self.field_application_receiver(head) {
                                    Ok(receiver) => receiver,
                                    Err(error) => {
                                        // An overloaded head: every interpretation of the
                                        // whole application (the pin's `elabAppAux`).
                                        if !explicit
                                            && let Some((name, candidates)) =
                                                overload::ambiguous_head(&error, head)
                                        {
                                            values.push(self.overloaded(
                                                head,
                                                Some(arguments),
                                                &name,
                                                &candidates,
                                                expected.as_ref(),
                                                false,
                                            )?);
                                            continue;
                                        }
                                        return Err(error);
                                    }
                                };
                                if receiver.is_some() {
                                    self.refuse_reference_metadata();
                                }
                                match receiver {
                                    Some(record_terms::FieldReceiver::Syntax(
                                        receiver,
                                        field,
                                        at,
                                    )) => {
                                        tasks.push(Task::Projection(
                                            field, at, arguments, expected, explicit, true,
                                        ));
                                        tasks.push(Task::Visit(receiver, None, true));
                                    }
                                    Some(record_terms::FieldReceiver::Elaborated(
                                        receiver,
                                        field,
                                        at,
                                    )) => {
                                        values.push(receiver);
                                        tasks.push(Task::Projection(
                                            field, at, arguments, expected, explicit, true,
                                        ));
                                    }
                                    // `.c a b`: the head resolves against the expected type
                                    // of the whole application (`elabAppFn`'s dotIdent case).
                                    None if head.kind()
                                        == Some(&parser_kind(&["Term", "dotIdent"])) =>
                                    {
                                        let Syntax::Node { args, .. } = head else {
                                            return Err(failure(SourceInferenceError::Scope));
                                        };
                                        let function =
                                            match self.dotted_identifier(args, expected.as_ref()) {
                                                Ok(function) => function,
                                                Err(problem) => {
                                                    if !explicit
                                                        && let Some((name, candidates)) =
                                                            overload::ambiguous_head(&problem, head)
                                                    {
                                                        values.push(self.overloaded(
                                                            head,
                                                            Some(arguments),
                                                            &name,
                                                            &candidates,
                                                            expected.as_ref(),
                                                            false,
                                                        )?);
                                                        continue;
                                                    }
                                                    let blocker = self.notation_type_unavailable(
                                                        &problem,
                                                        expected.as_ref(),
                                                    )?;
                                                    if !attempts.iter().any(|attempt| {
                                                        matches!(attempt, Attempt::Argument(_))
                                                    }) && !local_inference_owns(
                                                        self,
                                                        &attempts,
                                                        blocker.as_ref(),
                                                    )? && let Some(term) = self
                                                        .postpone_expected_notation(
                                                            syntax,
                                                            expected.as_ref(),
                                                            true,
                                                            &problem,
                                                        )?
                                                    {
                                                        values.push(term);
                                                        continue;
                                                    }
                                                    blocked_application = blocker;
                                                    return Err(problem);
                                                }
                                            };
                                        values.push(function);
                                        tasks.push(Task::Function(arguments, expected, explicit));
                                    }
                                    None => {
                                        tasks.push(Task::Function(arguments, expected, explicit));
                                        tasks.push(
                                            if matches!(head, Syntax::Ident { .. })
                                                || head.kind()
                                                    == Some(&parser_kind(&["Term", "explicitUniv"]))
                                            {
                                                Task::Elaborate(head, None, false)
                                            } else {
                                                Task::Visit(head, None, false)
                                            },
                                        );
                                    }
                                }
                            }
                            Task::Function(arguments, expected, explicit) => {
                                let function =
                                    values.pop().expect("function task follows its visit");
                                if self.is_header_deferred_placeholder(&function.value) {
                                    values
                                        .push(self.header_deferred_placeholder(expected.as_ref())?);
                                    continue;
                                }
                                if let Some(info) =
                                    self.eliminator_info(&function, arguments, explicit)?
                                {
                                    return Ok(Step::Eliminator {
                                        function,
                                        arguments,
                                        info,
                                        expected,
                                    });
                                } else if application::has_named(arguments) {
                                    tasks.push(Task::NamedNext(self.start_named_application(
                                        function, arguments, expected, explicit,
                                    )?));
                                } else {
                                    tasks.push(Task::Apply(
                                        function,
                                        Arguments::Plain(arguments),
                                        expected,
                                        explicit,
                                    ));
                                }
                            }
                            Task::ForCollection(expected) => {
                                let collection = values.pop().expect("loop collection visit");
                                let collection = self.finish_term(collection, expected.as_ref())?;
                                // Numeric defaults must precede dependent callback
                                // checking, so the admitted ForIn' dictionary can
                                // supply the element and membership proof types.
                                self.resolve_collection_defaults(&collection.type_)?;
                                values.push(self.finish_term(collection, expected.as_ref())?);
                            }
                            Task::NamedNext(mut state) => {
                                if state.initial() {
                                    if state.has_arguments()
                                        && self
                                            .application_type_unavailable(state.function_type())?
                                            .is_some()
                                    {
                                        self.resolve_instances(false)?;
                                        if let Some(blocker) = self
                                            .application_type_unavailable(state.function_type())?
                                        {
                                            blocked_application = Some(blocker);
                                            blocked_initial_application =
                                                Some(Task::NamedNext(state));
                                            return Err(failure(
                                                SourceInferenceError::ExpectedFunction,
                                            ));
                                        }
                                    }
                                    return Ok(Step::NamedEliminator(state));
                                }
                                let next = self.next_named_argument(&mut state);
                                if matches!(
                                    &next,
                                    Err(NatDefinitionElabError::Inference(
                                        SourceInferenceError::ExpectedFunction
                                            | SourceInferenceError::InvalidNamedArgument(_)
                                    ))
                                ) {
                                    if self.function_coercion_is_absent(state.function_type())? {
                                        return Err(failure(
                                            SourceInferenceError::FunctionCoercionAbsent,
                                        ));
                                    }
                                    blocked_application =
                                        self.application_type_unavailable(state.function_type())?;
                                    if blocked_application.is_some() {
                                        return Err(failure(
                                            SourceInferenceError::ExpectedFunction,
                                        ));
                                    }
                                }
                                if let Some(argument) = next? {
                                    match argument.value {
                                        application::ApplicationValue::Syntax(syntax) => {
                                            tasks.push(Task::NamedArgument(
                                                state,
                                                argument.codomain,
                                            ));
                                            tasks.push(Task::CheckArgument(
                                                syntax,
                                                argument.domain,
                                                argument.infer_exception_action,
                                            ));
                                        }
                                        application::ApplicationValue::Elaborated(value) => {
                                            let value = if argument.infer_exception_action {
                                                self.finish_do_exception_action(
                                                    value,
                                                    &argument.domain,
                                                )?
                                            } else {
                                                let value = self
                                                    .finish_term(value, Some(&argument.domain))?;
                                                self.constrain_type(
                                                    &value.type_,
                                                    &argument.domain,
                                                )?;
                                                value
                                            };
                                            self.add_named_argument(
                                                &mut state,
                                                &argument.codomain,
                                                value,
                                            )?;
                                            tasks.push(Task::NamedNext(state));
                                        }
                                    }
                                } else {
                                    values.push(self.finish_named_application(state)?);
                                }
                            }
                            Task::NamedArgument(mut state, codomain) => {
                                let argument =
                                    values.pop().expect("named argument follows its value");
                                self.add_named_argument(&mut state, &codomain, argument)?;
                                tasks.push(Task::NamedNext(state));
                            }
                            Task::Apply(function, arguments, expected, explicit) => {
                                if !arguments.is_empty()
                                    && self
                                        .application_type_unavailable(&function.type_)?
                                        .is_some()
                                {
                                    // Known telescopes reach ordinary synthesis in
                                    // coerce_function. Only an unavailable initial
                                    // callee needs an earlier round here.
                                    self.resolve_instances(false)?;
                                    if let Some(blocker) =
                                        self.application_type_unavailable(&function.type_)?
                                    {
                                        // `elabAppArgs` postpones before consuming
                                        // arguments. Keep this continuation in its
                                        // lexical context; defaults can resume it
                                        // when no containing argument owns the type.
                                        blocked_application = Some(blocker);
                                        blocked_initial_application = Some(Task::Apply(
                                            function, arguments, expected, explicit,
                                        ));
                                        return Err(failure(
                                            SourceInferenceError::ExpectedFunction,
                                        ));
                                    }
                                }
                                tasks
                                    .push(Task::ApplyNext(function, arguments, expected, explicit));
                            }
                            Task::ApplyNext(function, arguments, expected, explicit) => {
                                if let Some((first, rest)) = arguments.split_first() {
                                    let function = if explicit {
                                        function
                                    } else {
                                        self.insert_implicits(
                                            function,
                                            ImplicitInsertion::ExplicitArgument,
                                        )?
                                    };
                                    let callee_type = function.type_.clone();
                                    let coerced = self.coerce_function(function);
                                    if matches!(
                                        &coerced,
                                        Err(NatDefinitionElabError::Inference(
                                            SourceInferenceError::ExpectedFunction
                                        ))
                                    ) {
                                        if self.function_coercion_is_absent(&callee_type)? {
                                            return Err(failure(
                                                SourceInferenceError::FunctionCoercionAbsent,
                                            ));
                                        }
                                        blocked_application =
                                            self.application_type_unavailable(&callee_type)?;
                                    }
                                    let function = coerced?;
                                    let ExprNode::ForallE {
                                        binder_type,
                                        body,
                                        binder_info,
                                        ..
                                    } = function.type_.node()
                                    else {
                                        return Err(failure(
                                            SourceInferenceError::ExpectedFunction,
                                        ));
                                    };
                                    let instance = *binder_info == BinderInfo::InstImplicit;
                                    let domain = self.projection_domain(binder_type.clone())?;
                                    let codomain = body.clone();
                                    // `shouldPropagateExpectedTypeFor` (vendored
                                    // Lean/Elab/App.lean:516-523): a hole, `?x` or `by` never
                                    // triggers early expected-type propagation.
                                    let propagates_early = ![
                                        ["Term", "hole"],
                                        ["Term", "syntheticHole"],
                                        ["Term", "byTactic"],
                                    ]
                                    .iter()
                                    .any(|kind| first.kind() == Some(&parser_kind(kind)));
                                    let propagates = !explicit || propagates_early;
                                    // Propagate the expected result before earlier written
                                    // arguments once the result depends on none of the arguments
                                    // left (`propagateExpectedType`, vendored
                                    // Lean/Elab/App.lean:563-603), skipping `Prop` and out-param
                                    // results (`resultIsOutParamSupport`).
                                    if propagates_early
                                        && !rest.is_empty()
                                        && let Some(expected) = &expected
                                        && self
                                            .application_result_out_param(&function, explicit)?
                                            .is_none()
                                        && let Some(result) = self.independent_result(
                                            &codomain,
                                            rest.len(),
                                            explicit,
                                        )?
                                        && self.instantiate(expected)? != Expr::sort(Level::zero())
                                    {
                                        self.constrain_result_hint(&result, expected)?;
                                    }
                                    // Propagate a known result before checking the last
                                    // explicit argument when the codomain does not depend
                                    // on that argument (e.g. Inhabited.mk (fun x => ...)),
                                    // unless it is an instance's output, which the pin
                                    // leaves to the instance (`resultIsOutParamSupport`),
                                    // Prop, which may need a Boolean result coercion, or
                                    // an application that still has defaults to insert
                                    // (`getResultingTypeCore?`).
                                    if rest.is_empty()
                                        && propagates
                                        && !codomain.has_loose_bvar(0)
                                        && let Some(expected) = &expected
                                        && (explicit
                                            || !self.has_optional_or_auto_parameter(&codomain)?)
                                        && self
                                            .application_result_out_param(&function, explicit)?
                                            .is_none()
                                        && self.instantiate(expected)? != Expr::sort(Level::zero())
                                    {
                                        self.do_operation_result_hint(
                                            &function, &codomain, expected,
                                        )?;
                                        self.constrain_result_hint(&codomain, expected)?;
                                    }
                                    tasks.push(Task::Argument(
                                        function, codomain, rest, expected, explicit,
                                    ));
                                    // Under `@`, the pin still synthesizes a bare `_` given for an
                                    // instance parameter (`processInstImplicitArg`, vendored
                                    // Lean/Elab/App.lean:903); `(_)` stays an ordinary hole.
                                    if explicit
                                        && instance
                                        && first.kind() == Some(&parser_kind(&["Term", "hole"]))
                                    {
                                        let value = self.instance_hole(domain.clone())?;
                                        values.push(Typed {
                                            value,
                                            type_: domain,
                                        });
                                    } else {
                                        tasks.push(Task::CheckArgument(first, domain, false));
                                    }
                                } else {
                                    values.push(if explicit {
                                        self.finish_explicit_term(function, expected.as_ref())?
                                    } else {
                                        self.settle_result_out_param(&function, explicit)?;
                                        self.finish_application(function, expected.as_ref())?
                                    });
                                }
                            }
                            Task::Argument(function, codomain, rest, expected, explicit) => {
                                let argument =
                                    values.pop().expect("argument task follows its visit");
                                let type_ =
                                    self.instantiate_codomain(&codomain, &argument.value)?;
                                tasks.push(Task::ApplyNext(
                                    Typed {
                                        value: Expr::app(function.value, argument.value),
                                        type_,
                                    },
                                    rest,
                                    expected,
                                    explicit,
                                ));
                            }
                            Task::Operator(tree, expected, postponed) => {
                                let visited =
                                    postponed.iter().filter(|postpone| !**postpone).count();
                                let start = values
                                    .len()
                                    .checked_sub(visited)
                                    .ok_or_else(|| failure(SourceInferenceError::Scope))?;
                                let mut visited = values.split_off(start).into_iter();
                                let mut leaves = Vec::with_capacity(postponed.len());
                                let mut holes = Vec::new();
                                for (index, postpone) in postponed.iter().enumerate() {
                                    if *postpone {
                                        // A hole of unknown type stands for the leaf meanwhile.
                                        let level = self.level()?;
                                        let type_ = self.hole(Expr::sort(level))?;
                                        let value = self.hole(type_.clone())?;
                                        holes.push((
                                            tree.leaves[index],
                                            value.clone(),
                                            type_.clone(),
                                        ));
                                        leaves.push(Typed { value, type_ });
                                    } else {
                                        leaves.push(
                                            visited.next().ok_or_else(|| {
                                                failure(SourceInferenceError::Scope)
                                            })?,
                                        );
                                    }
                                }
                                let result =
                                    self.finish_operator_tree(tree, leaves, expected.as_ref())?;
                                if holes.is_empty() {
                                    values.push(result);
                                } else {
                                    tasks.push(Task::PostponedLeaves(
                                        result,
                                        holes.iter().map(|(_, hole, _)| hole.clone()).collect(),
                                    ));
                                    for (syntax, _, type_) in holes.into_iter().rev() {
                                        let expected = self.instantiate(&type_)?;
                                        tasks.push(Task::Visit(syntax, Some(expected), true));
                                    }
                                }
                            }
                            Task::LetMatch(syntax, hole, type_) => {
                                let result = values.pop().expect("let of a waiting match");
                                let expected = self.instantiate(&type_)?;
                                tasks.push(Task::PostponedLeaves(result, vec![hole]));
                                tasks.push(Task::Visit(syntax, Some(expected), true));
                            }
                            Task::PostponedLeaves(result, holes) => {
                                let start = values
                                    .len()
                                    .checked_sub(holes.len())
                                    .ok_or_else(|| failure(SourceInferenceError::Scope))?;
                                let leaves = values.split_off(start);
                                for (hole, leaf) in holes.iter().zip(leaves) {
                                    self.constrain(hole, &leaf.value)?;
                                }
                                values.push(result);
                            }
                            Task::Infix(intrinsic, expected) => {
                                let right = values.pop().expect("infix right visit");
                                let left = values.pop().expect("infix left visit");
                                self.flush(false)?;
                                let notation =
                                    match crate::instances::numeric::notation(intrinsic.spelling())
                                    {
                                        Some((class, method))
                                            if self.has_numeric_class(class)? =>
                                        {
                                            Some(Name::from_components([class, method]))
                                        }
                                        _ => None,
                                    };
                                let negated = matches!(
                                    intrinsic,
                                    BoundedInfixIntrinsic::Membership { negated: true }
                                );
                                let swapped =
                                    matches!(intrinsic, BoundedInfixIntrinsic::Membership { .. });
                                let name = if let Some(name) = notation {
                                    name
                                } else {
                                    match intrinsic {
                                        BoundedInfixIntrinsic::Fixed { intrinsic, .. } => intrinsic,
                                        BoundedInfixIntrinsic::Membership { .. } => {
                                            Name::from_components(["Membership", "mem"])
                                        }
                                        BoundedInfixIntrinsic::ScalarBeq => {
                                            if self.instantiate(&left.type_)? == string_const()
                                                && self.instantiate(&right.type_)? == string_const()
                                            {
                                                Name::from_components(["String", "decEq"])
                                            } else {
                                                Name::from_components(["Nat", "beq"])
                                            }
                                        }
                                    }
                                };
                                let mut function = self.constant(&name)?;
                                let operands = if swapped {
                                    [right, left]
                                } else {
                                    [left, right]
                                };
                                for argument in operands {
                                    function = self.insert_implicits(
                                        function,
                                        ImplicitInsertion::ExplicitArgument,
                                    )?;
                                    let ExprNode::ForallE {
                                        binder_type, body, ..
                                    } = function.type_.node()
                                    else {
                                        return Err(failure(
                                            SourceInferenceError::ExpectedFunction,
                                        ));
                                    };
                                    let domain = binder_type.clone();
                                    let body = body.clone();
                                    let argument = self.finish_term(argument, Some(&domain))?;
                                    self.constrain_type(&argument.type_, &domain)?;
                                    function.type_ = self.substitute(&body, &argument.value)?;
                                    function.value = Expr::app(function.value, argument.value);
                                }
                                if negated {
                                    let mut not = self.constant(&Name::from_components(["Not"]))?;
                                    let ExprNode::ForallE {
                                        binder_type, body, ..
                                    } = not.type_.node()
                                    else {
                                        return Err(failure(
                                            SourceInferenceError::ExpectedFunction,
                                        ));
                                    };
                                    let (domain, body) = (binder_type.clone(), body.clone());
                                    let membership = self.finish_term(function, Some(&domain))?;
                                    self.constrain_type(&membership.type_, &domain)?;
                                    not.type_ = self.substitute(&body, &membership.value)?;
                                    not.value = Expr::app(not.value, membership.value);
                                    function = not;
                                }
                                values.push(self.finish_term(function, expected.as_ref())?);
                            }
                            Task::BinderNext(mut state) => {
                                if let Some(syntax) = self.next_telescope_domain(&mut state)? {
                                    tasks.push(Task::BinderDomain(state));
                                    tasks.push(Task::Visit(
                                        syntax,
                                        Some(self.type_expected()?),
                                        true,
                                    ));
                                } else {
                                    let expected = self.telescope_body_expected(&state)?;
                                    let syntax = state.body;
                                    tasks.push(Task::BinderBody(state));
                                    tasks.push(Task::Visit(syntax, expected, true));
                                }
                            }
                            Task::BinderDomain(mut state) => {
                                let domain = values.pop().expect("telescope domain visit");
                                self.open_telescope_group(&mut state, Some(domain))?;
                                tasks.push(Task::BinderNext(state));
                            }
                            Task::BinderBody(state) => {
                                let body = values.pop().expect("telescope body visit");
                                values.push(self.finish_telescope(state, body)?);
                            }
                            Task::Arrow(expected) => {
                                let right = values.pop().expect("arrow codomain visit");
                                let left = values.pop().expect("arrow domain visit");
                                let u = self.sort_level(&left)?;
                                let v = self.sort_level(&right)?;
                                let level = Level::try_smart_imax(u, v)
                                    .map_err(|_| failure(SourceInferenceError::Scope))?;
                                // `inferForallType` folds a whole telescope, then normalizes
                                // its sort once (vendored `Lean/Meta/InferType.lean:178-185`).
                                let level = if matches!(tasks.last(), Some(Task::Arrow(_))) {
                                    level
                                } else {
                                    level.normalize()
                                };
                                let body = right
                                    .value
                                    .lift_loose(0, 1)
                                    .map_err(|_| failure(SourceInferenceError::Scope))?;
                                // The pin's `elabArrow` (vendored Lean/Elab/Binders.lean:299-303)
                                // names the binder `a` under the reserved macro scope:
                                // `a._@._internal._hyg.0`. It shows when an index is promoted to a
                                // parameter (`@F.rec : {a : Nat} → …`).
                                let term = Typed {
                                    value: Expr::forall_e(
                                        Name::num(
                                            Name::from_components(["a", "_@", "_internal", "_hyg"]),
                                            0,
                                        ),
                                        left.value,
                                        body,
                                        BinderInfo::Default,
                                    ),
                                    type_: Expr::sort(level),
                                };
                                values.push(self.finish_term(term, expected.as_ref())?);
                            }
                            Task::LocalFunctionPrepared(build) => {
                                if let Some(annotation) = build.binding.annotation {
                                    tasks.push(Task::LocalFunctionAnnotation(build));
                                    tasks.push(Task::Visit(
                                        annotation,
                                        Some(self.type_expected()?),
                                        true,
                                    ));
                                } else if let Some(omitted) = build.omitted.clone() {
                                    // The omitted result's hole stands in for the
                                    // annotation the recursive path expects.
                                    values.push(Typed {
                                        value: omitted.body,
                                        type_: omitted.sort,
                                    });
                                    tasks.push(Task::LocalFunctionAnnotation(build));
                                } else {
                                    tasks.push(Task::LocalFunctionCheck(build));
                                }
                            }
                            Task::LocalFunctionAnnotation(mut build) => {
                                let annotation =
                                    values.pop().expect("local function annotation visit");
                                self.sort_level(&annotation)?;
                                build.result_type = Some(annotation.value.clone());
                                if build.binding.recursive {
                                    self.open_local_recursive_lambdas(&mut build)?;
                                    let mut params_incomplete = false;
                                    for parameter in build.parameters() {
                                        self.tick()?;
                                        if self.instantiate(&parameter.type_)?.has_expr_mvar() {
                                            params_incomplete = true;
                                            break;
                                        }
                                    }
                                    let active_rec_replays = tasks
                                        .iter()
                                        .filter(|task| {
                                            matches!(
                                                task,
                                                Task::LocalRecInferenceReplay(_)
                                                    | Task::LocalRecInferenceFinish(..)
                                            )
                                        })
                                        .count();
                                    if params_incomplete && active_rec_replays < 256 {
                                        let (replay, placeholder) =
                                            self.suspend_recursive_local_function(*build)?;
                                        let name = replay.build.binding.name.clone();
                                        let body = replay.build.binding.body;
                                        let expected = replay.build.expected.clone();
                                        values.push(placeholder);
                                        tasks.push(Task::LocalRecInferenceReplay(Box::new(replay)));
                                        tasks.push(Task::LetValue(
                                            name,
                                            None,
                                            body,
                                            expected,
                                            LetKind::LetRec,
                                        ));
                                    } else {
                                        let mut checkpoint = local_functions::Checkpoint::new(
                                            self,
                                            *build,
                                            tasks.len(),
                                            values.len(),
                                        )?;
                                        let (build, column) = checkpoint.begin(attempts.len());
                                        attempts.push(Attempt::LocalFunction(
                                            Box::new(checkpoint),
                                            pending.clone(),
                                        ));
                                        tasks.push(Task::LocalFunctionStart(
                                            Box::new(build),
                                            column,
                                        ));
                                    }
                                } else {
                                    tasks.push(Task::LocalFunctionCheck(build));
                                }
                            }
                            Task::LocalFunctionCheck(mut build) => {
                                self.remember_trace_body_binders(build.parameters());
                                let mut active = 0;
                                for attempt in &attempts {
                                    self.tick()?;
                                    if matches!(
                                        attempt,
                                        Attempt::LocalInference(..) | Attempt::LocalReplay(..)
                                    ) {
                                        active += 1;
                                    }
                                }
                                if active >= 256 {
                                    return Err(failure(SourceInferenceError::ResourceLimit));
                                }
                                if let Some(checkpoint) =
                                    local_functions::inference::Checkpoint::new(
                                        self,
                                        &mut build,
                                        tasks.len(),
                                        values.len(),
                                    )?
                                {
                                    build.checkpoint = Some(attempts.len());
                                    attempts.push(Attempt::LocalInference(
                                        Box::new(checkpoint),
                                        pending.clone(),
                                    ));
                                }
                                let value = build.binding.value;
                                let expected = build.result_type.clone();
                                tasks.push(Task::LocalFunctionValue(
                                    build,
                                    self.postponed_application_errors.len(),
                                ));
                                tasks.push(Task::Visit(value, expected, true));
                            }
                            Task::LocalFunctionStart(mut build, _) if build.well_founded => {
                                let postponed_start = self.postponed_application_errors.len();
                                let value = self.well_founded_local_function(&mut build)?;
                                values.push(value);
                                tasks.push(Task::LocalFunctionValue(build, postponed_start));
                            }
                            Task::LocalFunctionStart(mut build, column) => {
                                self.start_local_function_value(&mut build, column)?;
                                self.remember_trace_body_binders(build.parameters());
                                let value = build.value_syntax;
                                let expected = build.result_type.clone();
                                let postponed_start = self.postponed_application_errors.len();
                                if build.course_parameter.is_some() {
                                    if let Some(obligation) = build.precomputed_obligation.take() {
                                        self.discover_course_generalized_parameters(
                                            &obligation.value,
                                        )?;
                                        let expected_expr =
                                            expected.clone().expect("local course result");
                                        let course = self.start_course_of_values(expected_expr)?;
                                        tasks
                                            .push(Task::LocalFunctionValue(build, postponed_start));
                                        tasks.push(Task::LocalCourseValue(
                                            Box::new(course),
                                            obligation,
                                            postponed_start,
                                        ));
                                        tasks.push(Task::Visit(value, expected, true));
                                    } else {
                                        tasks.push(Task::LocalCourseOriginal(
                                            build,
                                            Box::new(self.start_recursive_body_obligation()),
                                            postponed_start,
                                        ));
                                        tasks.push(Task::Visit(value, expected, true));
                                    }
                                } else {
                                    tasks.push(Task::LocalFunctionValue(build, postponed_start));
                                    tasks.push(Task::Visit(value, expected, true));
                                }
                            }
                            Task::LocalCourseOriginal(build, saved, postponed_start) => {
                                self.require_no_postponed_recursion_since(postponed_start)?;
                                let original = values.pop().expect("local course original body");
                                let obligation =
                                    self.finish_recursive_body_obligation(*saved, original)?;
                                self.discover_course_generalized_parameters(&obligation.value)?;
                                let expected =
                                    build.result_type.clone().expect("local course result");
                                let course = self.start_course_of_values(expected.clone())?;
                                let value = build.value_syntax;
                                tasks.push(Task::LocalFunctionValue(build, postponed_start));
                                tasks.push(Task::LocalCourseValue(
                                    Box::new(course),
                                    obligation,
                                    postponed_start,
                                ));
                                tasks.push(Task::Visit(value, Some(expected), true));
                            }
                            Task::LocalCourseValue(course, obligation, postponed_start) => {
                                self.require_no_postponed_recursion_since(postponed_start)?;
                                let term = values.pop().expect("local course functional body");
                                values
                                    .push(self.finish_course_of_values(*course, obligation, term)?);
                            }
                            Task::LocalFunctionValue(build, postponed_start) => {
                                if build.checkpoint.is_some() {
                                    // Completed local bodies hand selected errors
                                    // to their own structural candidate checkpoint.
                                    self.require_no_postponed_recursion_since(postponed_start)?;
                                }
                                let value = values.pop().expect("local function value visit");
                                if let Some(omitted) = &build.omitted {
                                    self.settle_omitted_result(omitted)?;
                                }
                                if let Some(index) = build.checkpoint
                                    && let Some(Attempt::LocalFunction(checkpoint, _)) =
                                        attempts.get_mut(index)
                                {
                                    checkpoint.complete_source_body();
                                    checkpoint
                                        .cache_nonrecursive_obligation(self, &build, &value)?;
                                }
                                let used_recursion = build.binding.recursive
                                    && (build.partial
                                        || build.course_parameter.is_some()
                                        || build.well_founded
                                        || self.recursion.is_some());
                                if used_recursion && build.binding.attributes.macro_inline_requested
                                {
                                    return Err(NatDefinitionElabError::UnexpectedSyntax {
                                        expected: "macro_inline only on a nonrecursive local definition",
                                    });
                                }
                                let value = self.close_local_function(&build, value)?;
                                if let Some(index) = build.checkpoint {
                                    if index + 1 != attempts.len() {
                                        return Err(failure(SourceInferenceError::Scope));
                                    }
                                    let (saved_tasks, saved_values) = match attempts.pop() {
                                        Some(Attempt::LocalFunction(checkpoint, _)) => {
                                            checkpoint.end_trace_replay(self);
                                            (checkpoint.tasks, checkpoint.values)
                                        }
                                        Some(Attempt::LocalInference(checkpoint, _)) => {
                                            (checkpoint.tasks, checkpoint.values)
                                        }
                                        _ => return Err(failure(SourceInferenceError::Scope)),
                                    };
                                    if saved_tasks != tasks.len() || saved_values != values.len() {
                                        return Err(failure(SourceInferenceError::Scope));
                                    }
                                }
                                let value = if build.binding.recursive {
                                    self.defer_local_function(
                                        value,
                                        build.lift_name,
                                        build.partial.then_some(build.marker).flatten(),
                                        build.binding.attributes,
                                        build.executable,
                                    )?
                                } else {
                                    value
                                };
                                values.push(value);
                                // The pin elaborates the rest of the enclosing definition with a
                                // `let rec` (and so a `where` declaration) as a local without a value:
                                // it becomes the auxiliary `f.g` only once `f` is complete
                                // (`elabLetRec`, Lean/Elab/LetRec.lean:140-147: `withAuxLocalDecls`,
                                // then `registerLetRecsToLift`). Inside `f` it cannot unfold, as a
                                // `have` cannot. Its closure is an applied lambda, as in the
                                // pin's `mkAppN (mkLambdaFVars fvars body) mvars`.
                                if !build.replaying_continuation {
                                    let binding_kind = if build.binding.recursive {
                                        LetKind::LetRec
                                    } else if build.binding.opaque {
                                        LetKind::Have
                                    } else {
                                        LetKind::Let
                                    };
                                    tasks.push(Task::LetValue(
                                        build.binding.name,
                                        None,
                                        build.binding.body,
                                        build.expected,
                                        binding_kind,
                                    ));
                                }
                            }
                            Task::LocalRecInferenceReplay(replay) => {
                                let continuation =
                                    values.pop().expect("local rec continuation visit");
                                let locals = self.txn.lctx.clone();
                                let build = self.begin_recursive_local_replay(replay.build)?;
                                tasks.push(Task::LocalRecInferenceFinish(
                                    replay.placeholder,
                                    replay.type_,
                                    continuation,
                                    locals,
                                ));
                                let mut checkpoint = local_functions::Checkpoint::new(
                                    self,
                                    build,
                                    tasks.len(),
                                    values.len(),
                                )?;
                                let (build, column) = checkpoint.begin(attempts.len());
                                attempts.push(Attempt::LocalFunction(
                                    Box::new(checkpoint),
                                    pending.clone(),
                                ));
                                tasks.push(Task::LocalFunctionStart(Box::new(build), column));
                            }
                            Task::LocalRecInferenceFinish(
                                placeholder,
                                type_,
                                continuation,
                                locals,
                            ) => {
                                let value = values.pop().expect("replayed recursive local value");
                                self.txn.lctx = locals;
                                let continuation = self.finish_recursive_local_replay(
                                    placeholder,
                                    &type_,
                                    value,
                                    continuation,
                                )?;
                                values.push(continuation);
                            }
                            Task::LocalInferenceContinuation(replay) => {
                                let continuation = values.pop().expect("local continuation visit");
                                let index = attempts.len();
                                attempts.push(Attempt::LocalReplay(
                                    Box::new(local_functions::inference::ReplayCheckpoint::new(
                                        self,
                                        &continuation,
                                        tasks.len(),
                                        values.len(),
                                    )),
                                    pending.clone(),
                                ));
                                let (syntax, expected) = replay.begin(self);
                                tasks.push(Task::LocalInferenceFinish(replay, continuation, index));
                                tasks.push(Task::Visit(syntax, expected, true));
                            }
                            Task::LocalInferenceFinish(replay, continuation, index) => {
                                let value = values.pop().expect("resumed local function value");
                                let value = replay.finish(self, value, continuation)?;
                                if index + 1 != attempts.len() {
                                    return Err(failure(SourceInferenceError::Scope));
                                }
                                let Some(Attempt::LocalReplay(checkpoint, _)) = attempts.pop()
                                else {
                                    return Err(failure(SourceInferenceError::Scope));
                                };
                                if checkpoint.tasks != tasks.len()
                                    || checkpoint.values != values.len()
                                {
                                    return Err(failure(SourceInferenceError::Scope));
                                }
                                values.push(value);
                            }
                            Task::LetAnnotation(name, value, body, expected, binding_kind) => {
                                let annotation = values.pop().expect("let annotation visit");
                                self.sort_level(&annotation)?;
                                tasks.push(Task::LetValue(
                                    name,
                                    Some(annotation.value.clone()),
                                    body,
                                    expected,
                                    binding_kind,
                                ));
                                tasks.push(Task::Visit(value, Some(annotation.value), true));
                            }
                            Task::DoJoinValue(name, body, expected) => {
                                let value = values.pop().expect("do continuation visit");
                                // The suffix is checked in the OUTER lexical scope
                                // against the original expected monad, before alias
                                // reduction or branch-local binders can obscure it.
                                let result_type = expected.unwrap_or_else(|| value.type_.clone());
                                let value = self.do_join_thunk(value, &result_type)?;
                                // Treat a join as a function parameter while checking
                                // branches. Expanding its body here would duplicate
                                // pending dictionaries into dependent local contexts.
                                // LetBody still emits the actual checked core let.
                                let saved = self.txn.lctx.clone();
                                let id = FVarId(self.fresh_name()?);
                                self.txn.lctx.add_param(
                                    id.clone(),
                                    name.clone(),
                                    value.type_.clone(),
                                    BinderInfo::Default,
                                );
                                tasks.push(Task::LetBody(saved, id, name, value, LetKind::Let));
                                tasks.push(Task::Visit(body, Some(result_type), true));
                            }
                            Task::DoBindJoinStart(
                                name,
                                continuation,
                                body,
                                result_type,
                                annotated,
                            ) => {
                                let domain = if annotated {
                                    let annotation =
                                        values.pop().expect("nested do binder annotation");
                                    self.sort_level(&annotation)?;
                                    annotation.value
                                } else {
                                    let sort = self.type_expected()?;
                                    self.hole(sort)?
                                };
                                let continuation_type = Expr::forall_e(
                                    Name::anonymous(),
                                    domain,
                                    result_type
                                        .lift_loose(0, 1)
                                        .map_err(|_| failure(SourceInferenceError::Scope))?,
                                    BinderInfo::Default,
                                );
                                // Check normal actions against an opaque parameter
                                // first: their actual results determine its domain.
                                // No suffix expression guesses a record receiver type.
                                let saved = self.txn.lctx.clone();
                                let id = FVarId(self.fresh_name()?);
                                self.txn.lctx.add_param(
                                    id.clone(),
                                    name.clone(),
                                    continuation_type.clone(),
                                    BinderInfo::Default,
                                );
                                tasks.push(Task::DoBindJoinBody(
                                    saved,
                                    id,
                                    name,
                                    continuation,
                                    continuation_type,
                                ));
                                tasks.push(Task::Visit(body, Some(result_type), true));
                            }
                            Task::DoBindJoinBody(
                                saved,
                                id,
                                name,
                                continuation,
                                continuation_type,
                            ) => {
                                let body = values.pop().expect("nested do body visit");
                                self.flush(false)?;
                                self.txn.lctx = saved.clone();
                                // The suffix sees its original lexical scope and the
                                // domain inferred from normal actions (or annotation).
                                tasks.push(Task::DoBindJoinValue(saved, id, name, body));
                                tasks.push(Task::Visit(
                                    continuation,
                                    Some(continuation_type),
                                    true,
                                ));
                            }
                            Task::DoBindJoinValue(saved, id, name, body) => {
                                let continuation =
                                    values.pop().expect("nested do continuation visit");
                                values.push(body);
                                tasks.push(Task::LetBody(
                                    saved,
                                    id,
                                    name,
                                    continuation,
                                    LetKind::Let,
                                ));
                            }
                            Task::DoNestedAnnotation(body, expected, finish) => {
                                let annotation =
                                    values.pop().expect("dead nested do binder annotation");
                                self.sort_level(&annotation)?;
                                tasks.push(Task::Visit(body, expected, finish));
                            }
                            Task::LetValue(name, annotation, body, expected, binding_kind) => {
                                let mut value = values.pop().expect("let value visit");
                                if let Some(annotation) = annotation {
                                    value.type_ = annotation;
                                }
                                value.type_ = self.instantiate(&value.type_)?;
                                value.value = self.instantiate(&value.value)?;
                                let saved = self.txn.lctx.clone();
                                let id = FVarId(self.fresh_name()?);
                                if matches!(binding_kind, LetKind::LetRec) {
                                    self.register_partial_local_alias(&id, &value.value)?;
                                    self.remember_trace_auxiliary(&id);
                                }
                                if binding_kind.opaque() {
                                    // A `have` witness is checked, but cannot unfold in
                                    // the continuation's elaboration context.
                                    self.txn.lctx.add_param(
                                        id.clone(),
                                        name.clone(),
                                        value.type_.clone(),
                                        BinderInfo::Default,
                                    );
                                    self.opaque_locals.insert(id.clone());
                                } else {
                                    self.txn.lctx.add_let(
                                        id.clone(),
                                        name.clone(),
                                        value.type_.clone(),
                                        value.value.clone(),
                                    );
                                }
                                // Every input of a lowered written match is in scope now.
                                let mut body_expected = expected;
                                let mut matrix_abstraction = None;
                                if let Some((inputs, alternatives)) =
                                    self.pattern_typing_checks.remove(&name)
                                {
                                    let input_decls = inputs
                                        .iter()
                                        .map(|input| {
                                            self.txn.lctx.find_by_user_name(input).and_then(
                                                |decl| {
                                                    Some((
                                                        decl.id.clone(),
                                                        decl.user_name.clone(),
                                                        decl.value.clone()?,
                                                        decl.type_.clone(),
                                                    ))
                                                },
                                            )
                                        })
                                        .collect::<Option<Vec<_>>>();
                                    if let Some(input_decls) = input_decls {
                                        let discriminants: Vec<_> = input_decls
                                            .iter()
                                            .map(|(_, _, val, ty)| (val.clone(), ty.clone()))
                                            .collect();
                                        for (_, type_) in &discriminants {
                                            if let Some(blocker) =
                                                self.postponed_field_type_blocker(type_)?
                                                && match_receiver_is_owned(
                                                    self, &attempts, &blocker,
                                                )?
                                            {
                                                blocked_application = Some(blocker);
                                                return Err(failure(SourceInferenceError::Match(
                                                    matching::MatchError::ExpectedInductive,
                                                )));
                                            }
                                        }
                                        self.check_pattern_typing(&discriminants, &alternatives)?;
                                        // When a multi-discriminant match has a non-local
                                        // discriminant (e.g. `match System.Platform.numBits,
                                        // System.Platform.numBits_eq`), abstract it out of
                                        // dependent later discriminants and the expected target
                                        // into local parameters, matching Lean 4's `match`
                                        // motive construction.
                                        if input_decls.len() >= 2
                                            && let Some(expected_expr) = body_expected.as_ref()
                                        {
                                            let expected_inst = self.instantiate(expected_expr)?;
                                            let mut resolved_decls =
                                                Vec::with_capacity(input_decls.len());
                                            let mut ok = !expected_inst.has_expr_mvar()
                                                && !expected_inst.has_loose_bvars();
                                            for (outer_id, user_name, val, ty) in input_decls {
                                                let val = self.instantiate(&val)?;
                                                let ty = self.instantiate(&ty)?;
                                                if val.has_expr_mvar()
                                                    || ty.has_expr_mvar()
                                                    || ty.has_loose_bvars()
                                                {
                                                    ok = false;
                                                    break;
                                                }
                                                resolved_decls.push((outer_id, user_name, val, ty));
                                            }
                                            if ok
                                                && resolved_decls.iter().any(|(_, _, val, _)| {
                                                    !matches!(val.node(), ExprNode::FVar { .. })
                                                })
                                            {
                                                let saved_abs = self.txn.lctx.clone();
                                                let mut abstracted =
                                                    vec![false; resolved_decls.len()];
                                                let mut param_ids: Vec<Option<(FVarId, Name)>> =
                                                    vec![None; resolved_decls.len()];
                                                let mut types: Vec<Expr> = resolved_decls
                                                    .iter()
                                                    .map(|(_, _, _, ty)| ty.clone())
                                                    .collect();
                                                let mut target = expected_inst.clone();
                                                for i in 0..resolved_decls.len() {
                                                    let val = &resolved_decls[i].2;
                                                    if !abstracted[i]
                                                        && matches!(
                                                            val.node(),
                                                            ExprNode::FVar { .. }
                                                        )
                                                    {
                                                        continue;
                                                    }
                                                    let mut affects_later = false;
                                                    for ty in &types[(i + 1)..] {
                                                        let ab = self.kabstract_defeq(ty, val)?;
                                                        if ab.has_loose_bvar(0) {
                                                            affects_later = true;
                                                            break;
                                                        }
                                                    }
                                                    if !affects_later && !abstracted[i] {
                                                        continue;
                                                    }
                                                    let param_id = FVarId(self.fresh_name()?);
                                                    let param_name = self.fresh_name()?;
                                                    let param_expr = Expr::fvar(param_id.clone());
                                                    abstracted[i] = true;
                                                    param_ids[i] = Some((param_id, param_name));
                                                    for j in (i + 1)..resolved_decls.len() {
                                                        let ab =
                                                            self.kabstract_defeq(&types[j], val)?;
                                                        if ab.has_loose_bvar(0) {
                                                            types[j] =
                                                                self.substitute(&ab, &param_expr)?;
                                                            abstracted[j] = true;
                                                        }
                                                    }
                                                    let ab_target =
                                                        self.kabstract_defeq(&target, val)?;
                                                    if ab_target.has_loose_bvar(0) {
                                                        target = self
                                                            .substitute(&ab_target, &param_expr)?;
                                                    }
                                                }
                                                if abstracted.iter().any(|&flag| flag) {
                                                    let mut params = Vec::new();
                                                    for i in 0..resolved_decls.len() {
                                                        if !abstracted[i] {
                                                            continue;
                                                        }
                                                        let (param_id, param_name) =
                                                            match param_ids[i].take() {
                                                                Some(pair) => pair,
                                                                None => (
                                                                    FVarId(self.fresh_name()?),
                                                                    self.fresh_name()?,
                                                                ),
                                                            };
                                                        params.push((
                                                            param_id,
                                                            param_name,
                                                            types[i].clone(),
                                                            resolved_decls[i].0.clone(),
                                                            resolved_decls[i].1.clone(),
                                                        ));
                                                    }
                                                    let mut pi_type = target.clone();
                                                    let mut pi_ok = true;
                                                    for (param_id, param_name, param_ty, _, _) in
                                                        params.iter().rev()
                                                    {
                                                        let Ok(body_pi) =
                                                            pi_type.abstract_fvar(param_id, 0)
                                                        else {
                                                            pi_ok = false;
                                                            break;
                                                        };
                                                        pi_type = Expr::forall_e(
                                                            param_name.clone(),
                                                            param_ty.clone(),
                                                            body_pi,
                                                            BinderInfo::Default,
                                                        );
                                                    }
                                                    if pi_ok && self.known_type(&pi_type)?.is_some()
                                                    {
                                                        let mut kept_params = Vec::new();
                                                        for (
                                                            param_id,
                                                            param_name,
                                                            param_ty,
                                                            outer_id,
                                                            user_name,
                                                        ) in params
                                                        {
                                                            self.txn.lctx.add_param(
                                                                param_id.clone(),
                                                                user_name,
                                                                param_ty.clone(),
                                                                BinderInfo::Default,
                                                            );
                                                            kept_params.push((
                                                                param_id, param_name, param_ty,
                                                                outer_id,
                                                            ));
                                                        }
                                                        body_expected = Some(target);
                                                        matrix_abstraction =
                                                            Some(MatrixAbstraction {
                                                                saved: saved_abs,
                                                                params: kept_params,
                                                            });
                                                    } else {
                                                        self.txn.lctx = saved_abs;
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                                tasks.push(Task::LetBody(saved, id, name, value, binding_kind));
                                if let Some(abstraction) = matrix_abstraction {
                                    tasks.push(Task::MatrixAbstraction(Box::new(abstraction)));
                                }
                                tasks.push(Task::Visit(body, body_expected, true));
                            }
                            Task::MatrixAbstraction(abs) => {
                                self.resolve_instances(false)?;
                                self.flush(false)?;
                                for (param_id, _, _, _) in &abs.params {
                                    if self.equations_mention(param_id)? {
                                        self.flush(true)?;
                                        self.resolve_instances(false)?;
                                        break;
                                    }
                                }
                                let mut body = values.pop().expect("matrix abstraction body");
                                body.value = self.instantiate(&body.value)?;
                                body.type_ = self.instantiate(&body.type_)?;
                                let mut value = body.value;
                                let mut type_ = body.type_;
                                for (param_id, param_name, param_ty, _) in abs.params.iter().rev() {
                                    let param_ty = self.instantiate(param_ty)?;
                                    value = Expr::lam(
                                        param_name.clone(),
                                        param_ty,
                                        value
                                            .abstract_fvar(param_id, 0)
                                            .map_err(|_| failure(SourceInferenceError::Scope))?,
                                        BinderInfo::Default,
                                    );
                                }
                                for (param_id, _, _, outer_id) in &abs.params {
                                    let outer_expr = Expr::fvar(outer_id.clone());
                                    value = Expr::app(value, outer_expr.clone());
                                    let abstract_ty = type_
                                        .abstract_fvar(param_id, 0)
                                        .map_err(|_| failure(SourceInferenceError::Scope))?;
                                    type_ = self.substitute(&abstract_ty, &outer_expr)?;
                                }
                                values.push(Typed { value, type_ });
                                self.txn.lctx = abs.saved;
                            }
                            Task::PrivateDecl(state) => {
                                let term = values.pop().expect("private_decl% term visit");
                                let bridged = self.finish_private_decl(*state, term)?;
                                values.push(bridged);
                            }
                            Task::LetBody(saved, id, name, value, binding_kind) => {
                                if binding_kind.opaque() {
                                    // Do not postpone equations over the assertion past the
                                    // context that gives it its opaque interpretation. The
                                    // others stay pending, as at the pin: a numeral's type may
                                    // still be defaulted (`have h : 1 = 1 := rfl`).
                                    self.flush(false)?;
                                    if self.equations_mention(&id)? {
                                        self.flush(true)?;
                                    }
                                    self.opaque_locals.remove(&id);
                                } else {
                                    self.close_let_equations(&id, &value.value)?;
                                }
                                // Retain `matrix_aliases` entries past `Task::LetBody`: `id` is a
                                // unique fresh `FVarId` governed by `lctx`, and tactic goals /
                                // synthetic holes captured inside a match branch (e.g. `by match
                                // x, y with | (a, b), (c, d) => rw [...]`) elaborate their tactic
                                // scripts *after* `Task::LetBody` exits and must still resolve
                                // pattern names to the branch's constructor field locals.
                                let mut body = values.pop().expect("let body visit");
                                body.value = self.instantiate(&body.value)?;
                                body.type_ = self.instantiate(&body.type_)?;
                                if !matches!(binding_kind, LetKind::LetRec)
                                    && let Some(local) = self.txn.lctx.find(&id).cloned()
                                {
                                    // The pin's hole for a waiting coercion is opaque, so it
                                    // is applied to a `let` variable too (`mkMVarApp`).
                                    let local = [local];
                                    if self.capture_bound_coercions(&local, &saved, &body)? {
                                        body.value = self.instantiate(&body.value)?;
                                        body.type_ = self.instantiate(&body.type_)?;
                                    }
                                    let [local] = local;
                                    if binding_kind.opaque() {
                                        self.capture_bound_metavars(&[local], &saved, &mut body)?;
                                    } else {
                                        self.move_goals_past_let(
                                            &local,
                                            &value.value,
                                            &saved,
                                            &mut body,
                                        )?;
                                    }
                                }
                                let abstract_body = body
                                    .value
                                    .abstract_fvar(&id, 0)
                                    .map_err(|_| failure(SourceInferenceError::Scope))?;
                                let abstract_type = body
                                    .type_
                                    .abstract_fvar(&id, 0)
                                    .map_err(|_| failure(SourceInferenceError::Scope))?;
                                let type_ = self.substitute(&abstract_type, &value.value)?;
                                let value = if binding_kind.inline() {
                                    // `letI`/`haveI`: the value replaces the variable.
                                    self.substitute(&abstract_body, &value.value)?
                                } else if matches!(binding_kind, LetKind::LetRec)
                                    && self.collect_partial_locals()
                                {
                                    // Only this compiler-created binder is
                                    // substituted. Its value is still opaque,
                                    // and even an unused helper remains an
                                    // independently checked predefinition.
                                    // Retaining an unused argument here would
                                    // invent an owner-to-helper SCC edge.
                                    self.substitute(&abstract_body, &value.value)?
                                } else if matches!(binding_kind, LetKind::LetRec) {
                                    Expr::app(
                                        Expr::lam(
                                            name,
                                            value.type_,
                                            abstract_body,
                                            BinderInfo::Default,
                                        ),
                                        value.value,
                                    )
                                } else {
                                    Expr::let_e(
                                        name,
                                        value.type_,
                                        value.value,
                                        abstract_body,
                                        binding_kind.opaque(),
                                    )
                                };
                                values.push(Typed { value, type_ });
                                self.txn.lctx = saved;
                            }
                        }
                    }
                    if let Some(result) = tactic_result.take() {
                        return Ok(Step::Complete(TermResult::Tactic(result)));
                    }
                    let [result] = values.as_slice() else {
                        return Err(failure(SourceInferenceError::Scope));
                    };
                    Ok(Step::Complete(TermResult::Term(result.clone())))
                });
                match step {
                    Ok(Step::Complete(result)) => break Ok(result),
                    Ok(Step::SyntaxChoice {
                        alternatives,
                        arguments,
                        expected,
                        explicit,
                    }) => match self.syntax_choice(
                        alternatives,
                        arguments,
                        expected.as_ref(),
                        explicit,
                    ) {
                        Ok(term) => values.push(term),
                        Err(problem) => break Err(problem),
                    },
                    Ok(Step::ExpandTerm {
                        syntax,
                        expected,
                        finish,
                        locals,
                    }) => match self.imported_tactic_term(syntax, expected.clone(), finish) {
                        Ok(Some(term)) => {
                            if let Some(locals) = locals
                                && let Err(problem) =
                                    self.observe_term(syntax, term.clone(), locals)
                            {
                                break Err(problem);
                            }
                            values.push(term);
                        }
                        Ok(None) => resume = Some(Task::Elaborate(syntax, expected, finish)),
                        Err(problem) => break Err(problem),
                    },
                    Ok(Step::StartLocalFunction(binding, expected)) => {
                        match self.start_local_function(binding, expected) {
                            Ok(build) => {
                                resume = Some(Task::LocalFunctionPrepared(Box::new(build)));
                            }
                            Err(problem) => break Err(problem),
                        }
                    }
                    Ok(Step::Substitute {
                        args,
                        expected,
                        finish,
                    }) => {
                        let mut term = self.substitution(args, expected.as_ref());
                        if finish {
                            term = term.and_then(|term| self.finish_term(term, expected.as_ref()));
                        }
                        match term {
                            Ok(term) => values.push(term),
                            Err(problem) => break Err(problem),
                        }
                    }
                    Ok(Step::Eliminator {
                        function,
                        arguments,
                        info,
                        expected,
                    }) => match self
                        .eliminator_application(function, arguments, info, expected.clone())
                        .and_then(|term| self.finish_explicit_term(term, expected.as_ref()))
                    {
                        Ok(term) => values.push(term),
                        Err(problem) => break Err(problem),
                    },
                    Ok(Step::NamedEliminator(mut state)) => {
                        match self.named_eliminator_application(&state) {
                            Ok(Some(term)) => values.push(term),
                            Ok(None) => {
                                // Resume the same tick after the initial head check.
                                state.start();
                                resume = Some(Task::NamedNext(state));
                            }
                            Err(problem) => break Err(problem),
                        }
                    }
                    Ok(Step::Rewritten {
                        syntax,
                        expected,
                        finish,
                    }) => match self.term_prepared_with_field(&syntax, expected, None, finish) {
                        Ok(term) => values.push(term),
                        Err(problem) => break Err(problem),
                    },
                    Ok(Step::AdvanceProof(mut proof)) => match self.advance_proof(&mut proof) {
                        Ok(action) => resume = Some(Task::ProofAdvanced(proof, Box::new(action))),
                        Err(problem) => break Err(problem),
                    },
                    Err(problem) => break Err(problem),
                }
            };
            // A provider's contains() has no error return. Charge its latched
            // trace fault before first/try can backtrack past the callback.
            let work = self.charge_equation_macro_work();
            if let Err(problem) = &result
                && equation_theorems::macro_replay::capture_stopped(problem)
            {
                return result;
            }
            work?;
            match result {
                Ok(value) => return Ok(value),
                Err(mut problem) => {
                    if let Some(blocker) = escaping_owned_blocker {
                        return Err(failure(SourceInferenceError::OwnedMacroSuspension {
                            blocker: blocker.id,
                            problem: Box::new(blocker.problem),
                        }));
                    }
                    let suspended = matches!(
                        problem,
                        NatDefinitionElabError::Inference(
                            SourceInferenceError::OwnedMacroSuspension { .. }
                        )
                    );
                    if let NatDefinitionElabError::Inference(
                        SourceInferenceError::OwnedMacroSuspension {
                            blocker,
                            problem: original,
                        },
                    ) = problem
                    {
                        blocked_application = Some(blocker);
                        problem = *original;
                    }
                    if let Some(blocker) = &blocked_application {
                        let mut owner = None;
                        for (index, attempt) in attempts.iter().enumerate().rev() {
                            self.tick()?;
                            if let Attempt::LocalInference(checkpoint, _) = attempt
                                && checkpoint.owns(self, blocker)?
                            {
                                owner = Some(index);
                                break;
                            }
                        }
                        if let Some(index) = owner {
                            if !tactics::backtrack::recoverable(&problem) {
                                return Err(problem);
                            }
                            let Attempt::LocalInference(checkpoint, queue) = attempts.remove(index)
                            else {
                                return Err(failure(SourceInferenceError::Scope));
                            };
                            attempts.truncate(index);
                            tasks.truncate(checkpoint.tasks);
                            values.truncate(checkpoint.values);
                            checkpoint.restore(self);
                            pending = queue;
                            let (replay, placeholder) = checkpoint.suspend(self)?;
                            let binding = replay.binding();
                            let (name, body, opaque) =
                                (binding.name.clone(), binding.body, binding.opaque);
                            let expected = replay.expected();
                            values.push(placeholder);
                            tasks.push(Task::LocalInferenceContinuation(Box::new(replay)));
                            tasks.push(Task::LetValue(
                                name,
                                None,
                                body,
                                expected,
                                if opaque { LetKind::Have } else { LetKind::Let },
                            ));
                            continue;
                        }
                    }
                    if let Some(blocker) = &blocked_application
                        && containing_argument.is_none()
                    {
                        let blockers = [postponed::Blocker {
                            id: blocker.clone(),
                            problem: problem.clone(),
                        }];
                        for (index, attempt) in attempts.iter().enumerate().rev() {
                            self.tick()?;
                            if let Attempt::Argument(checkpoint) = attempt
                                && let Some(owner) = checkpoint.owned_blocker(self, &blockers)?
                            {
                                blocked_application = Some(owner.id);
                                containing_argument = Some(index);
                                break;
                            }
                        }
                        if containing_argument.is_none() {
                            containing_local_replay = attempts
                                .iter()
                                .rposition(|attempt| matches!(attempt, Attempt::LocalReplay(..)));
                            if containing_local_replay.is_some() {
                                if !tactics::backtrack::recoverable(&problem) {
                                    return Err(problem);
                                }
                            } else {
                                if let Some(application) = blocked_initial_application
                                    && self.resolve_next_default_instance()?
                                {
                                    // The pin retries postponed initial applications
                                    // between default-instance rounds. Do not close
                                    // their locals, drop pending argument work, or
                                    // refund the unsuccessful attempt's budget.
                                    tasks.push(application);
                                    continue;
                                }
                                if self.tactic_macro_depth != 0 {
                                    return Err(failure(
                                        SourceInferenceError::OwnedMacroSuspension {
                                            blocker: blocked_application
                                                .expect("unowned blocked application"),
                                            problem: Box::new(problem),
                                        },
                                    ));
                                }
                                if suspended {
                                    return Err(failure(SourceInferenceError::TacticMacro(
                                    crate::tactic_macros::TacticMacroError::Unsupported(
                                        "a generated term awaits an argument outside the current source driver".into(),
                                    ),
                                )));
                                }
                                if self.allow_binder_postpone {
                                    self.binder_suspension = blocked_application;
                                }
                                return Err(problem);
                            }
                        }
                    }
                    // At a known type `{}` can still be `∅` when it cannot be a structure.
                    let other_reading = matches!(
                        attempts.last(),
                        Some(Attempt::EmptyBraces(choice, _)) if choice.rules_out_structure(&problem)
                    );
                    if blocked_application.is_none()
                        && !other_reading
                        && !tactics::backtrack::recoverable(&problem)
                    {
                        return Err(problem);
                    }
                    loop {
                        let Some(attempt) = attempts.pop() else {
                            return Err(problem);
                        };
                        if let Some(target) = containing_argument {
                            if attempts.len() > target {
                                // This is suspension, not a failing tactic.
                                // The target's complete checkpoint restores all
                                // nested choices and work, retaining spent fuel.
                                self.tick()?;
                                continue;
                            }
                            if attempts.len() != target || !matches!(&attempt, Attempt::Argument(_))
                            {
                                return Err(failure(SourceInferenceError::Scope));
                            }
                        }
                        if let Some(target) = containing_local_replay {
                            if attempts.len() > target {
                                self.tick()?;
                                continue;
                            }
                            if attempts.len() != target
                                || !matches!(&attempt, Attempt::LocalReplay(..))
                            {
                                return Err(failure(SourceInferenceError::Scope));
                            }
                        }
                        match attempt {
                            Attempt::Argument(checkpoint) => {
                                tasks.truncate(checkpoint.tasks);
                                values.truncate(checkpoint.values);
                                checkpoint.restore(self, &mut pending);
                                self.tick()?;
                                if let Some(blocker) = &blocked_application
                                    && let Some(value) = checkpoint.postpone(
                                        self,
                                        &mut pending,
                                        blocker,
                                        &problem,
                                    )?
                                {
                                    if checkpoint.hole.is_none() {
                                        values.push(value);
                                    }
                                    break;
                                }
                                if containing_argument.is_some() {
                                    return Err(failure(SourceInferenceError::Scope));
                                }
                                if checkpoint.hole.is_some()
                                    && !matches!(
                                        &problem,
                                        NatDefinitionElabError::Inference(
                                            SourceInferenceError::Recursion(
                                                recursion::RecursionError::GeneralizeParameter { .. }
                                            )
                                        )
                                    )
                                {
                                    // Synthetic argument errors belong to the
                                    // selected term. `first` may still roll back
                                    // an explicit later failure, but cannot turn
                                    // a bad postponed `exact` into success.
                                    // Motive generalization is an immediate
                                    // retry signal; other recursion diagnostics
                                    // surface at their completed body boundary.
                                    self.postponed_application_errors.push(problem.clone());
                                    break;
                                }
                            }
                            Attempt::LocalFunction(mut checkpoint, queue) => {
                                tasks.truncate(checkpoint.tasks);
                                values.truncate(checkpoint.values);
                                checkpoint.restore(self);
                                pending = queue;
                                self.tick()?;
                                if checkpoint.retry(&problem) {
                                    checkpoint.start_trace_replay(self);
                                    let (build, column) = checkpoint.begin(attempts.len());
                                    attempts
                                        .push(Attempt::LocalFunction(checkpoint, pending.clone()));
                                    tasks.push(Task::LocalFunctionStart(Box::new(build), column));
                                    break;
                                }
                            }
                            Attempt::LocalInference(checkpoint, queue) => {
                                tasks.truncate(checkpoint.tasks);
                                values.truncate(checkpoint.values);
                                checkpoint.restore(self);
                                pending = queue;
                                self.tick()?;
                            }
                            Attempt::LocalReplay(checkpoint, queue) => {
                                tasks.truncate(checkpoint.tasks);
                                values.truncate(checkpoint.values);
                                pending = queue;
                                let continuation = checkpoint.fail(self, problem.clone());
                                self.tick()?;
                                values.push(continuation);
                                break;
                            }
                            Attempt::EmptyBraces(mut choice, queue) => {
                                tasks.truncate(choice.tasks);
                                values.truncate(choice.values);
                                choice.restore(self);
                                pending = queue;
                                self.tick()?;
                                match choice.next_reading(problem) {
                                    Ok(expected) => {
                                        tasks.push(Task::EmptyBracesComplete(attempts.len()));
                                        attempts
                                            .push(Attempt::EmptyBraces(choice, pending.clone()));
                                        tasks.push(Task::Visit(
                                            record_terms::empty_collection_notation(),
                                            Some(expected),
                                            true,
                                        ));
                                        break;
                                    }
                                    Err(reason) => problem = reason,
                                }
                            }
                            Attempt::Proof(mut checkpoint, queue) => {
                                tasks.truncate(checkpoint.tasks);
                                values.truncate(checkpoint.values);
                                checkpoint.restore(self);
                                pending = queue;
                                self.tick()?;
                                // Motive discovery belongs to the enclosing
                                // recursion driver, not a tactic alternative.
                                if matches!(
                                    &problem,
                                    NatDefinitionElabError::Inference(
                                        SourceInferenceError::Recursion(
                                            recursion::RecursionError::GeneralizeParameter { .. }
                                        )
                                    )
                                ) {
                                    continue;
                                }
                                if checkpoint.retry() {
                                    let proof = checkpoint.begin(self, attempts.len())?;
                                    attempts.push(Attempt::Proof(checkpoint, pending.clone()));
                                    tasks.push(Task::Proof(proof));
                                    break;
                                }
                                if checkpoint.optional() {
                                    tasks.push(Task::Proof(checkpoint.original()));
                                    break;
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    fn suffices_parts<'a>(
        &mut self,
        parts: &'a [Syntax],
    ) -> Result<(Name, &'a Syntax, &'a Syntax, &'a Syntax), NatDefinitionElabError> {
        let [keyword, declaration, separator, witness] = parts else {
            return Err(failure(SourceInferenceError::Scope));
        };
        expect_atom(keyword, "suffices", "suffices keyword")?;
        if separator.kind() == Some(&Name::from_components(["null"])) {
            expect_empty_null(separator, "suffices linebreak")?;
        } else {
            expect_atom(separator, ";", "suffices separator")?;
        }
        let parts = expect_node(
            declaration,
            &parser_kind(&["Term", "sufficesDecl"]),
            3,
            "suffices declaration",
        )?;
        // `atomic (group (binderIdent " : ")) <|> hygieneInfo`.
        let name = if parts[0].kind() == Some(&Name::from_components(["group"])) {
            let [id, colon] = expect_node(
                &parts[0],
                &Name::from_components(["group"]),
                2,
                "suffices binder",
            )?
            else {
                return Err(failure(SourceInferenceError::Scope));
            };
            expect_atom(colon, ":", "suffices binder colon")?;
            let Syntax::Ident { val, .. } = id else {
                return Err(failure(SourceInferenceError::Scope));
            };
            if val.is_anonymous() {
                return Err(NatDefinitionElabError::AnonymousReferenceName);
            }
            val.clone()
        } else {
            let hygiene = expect_node(
                &parts[0],
                &Name::from_components(["hygieneInfo"]),
                1,
                "suffices hygiene",
            )?;
            if !matches!(&hygiene[0], Syntax::Ident { val, preresolved, .. } if val.is_anonymous() && preresolved.is_empty())
            {
                return Err(failure(SourceInferenceError::Scope));
            }
            Name::from_components(["this"])
        };
        let continuation = if parts[2].kind() == Some(&parser_kind(&["Term", "byTactic'"])) {
            &parts[2]
        } else {
            let rhs = expect_node(
                &parts[2],
                &parser_kind(&["Term", "fromTerm"]),
                2,
                "suffices continuation",
            )?;
            expect_atom(&rhs[0], "from", "suffices proof introducer")?;
            &rhs[1]
        };
        Ok((name, &parts[1], witness, continuation))
    }

    fn let_parts<'a>(
        &mut self,
        kind: &Name,
        parts: &'a [Syntax],
    ) -> Result<local_functions::Binding<'a>, NatDefinitionElabError> {
        let recursive = kind == &parser_kind(&["Term", "letrec"]);
        let let_fun = kind == &parser_kind(&["Term", "let_fun"]);
        let opaque = let_fun
            || kind == &parser_kind(&["Term", "have"])
            || kind == &parser_kind(&["Term", "haveI"]);
        let (declaration, separator, body, termination, attributes) = if recursive {
            let [keywords, declarations, separator, body] = parts else {
                return Err(failure(SourceInferenceError::Scope));
            };
            let [keyword, rec] = expect_node(
                keywords,
                &Name::str(Name::anonymous(), "group"),
                2,
                "let rec keywords",
            )?
            else {
                return Err(failure(SourceInferenceError::Scope));
            };
            expect_atom(keyword, "let", "recursive local keyword")?;
            expect_atom(rec, "rec", "recursive local keyword")?;
            let declarations = expect_node(
                declarations,
                &parser_kind(&["Term", "letRecDecls"]),
                1,
                "local recursive group",
            )?;
            let [declaration] =
                expect_null_args(&declarations[0], "single local recursive definition")?
            else {
                return Err(failure(SourceInferenceError::Scope));
            };
            let declaration = expect_node(
                declaration,
                &parser_kind(&["Term", "letRecDecl"]),
                4,
                "local recursive definition",
            )?;
            // A local declaration's doc comment has no meaning the kernel sees.
            match expect_null_args(&declaration[0], "local doc comment")? {
                [] => {}
                [doc] => {
                    let doc = expect_node(
                        doc,
                        &parser_kind(&["Command", "docComment"]),
                        2,
                        "local doc comment",
                    )?;
                    expect_atom(&doc[0], "/--", "local doc comment opener")?;
                }
                _ => {
                    return Err(NatDefinitionElabError::UnexpectedSyntax {
                        expected: "one local doc comment",
                    });
                }
            }
            let attributes = scope::simp::local_attributes(&declaration[1])?;
            let termination = recursion::termination_hint(&declaration[3], true)?;
            (&declaration[2], separator, body, termination, attributes)
        } else if let_fun {
            let [keyword, declaration, separator, body] = parts else {
                return Err(failure(SourceInferenceError::Scope));
            };
            if !matches!(keyword, Syntax::Atom { val, .. } if val == "let_fun" || val == "let_λ") {
                return Err(NatDefinitionElabError::UnexpectedSyntax {
                    expected: "let_fun or let_λ",
                });
            }
            self.note_let_fun(keyword)?;
            (
                declaration,
                separator,
                body,
                None,
                scope::simp::LocalAttributes::default(),
            )
        } else {
            let [keyword, config, declaration, separator, body] = parts else {
                return Err(failure(SourceInferenceError::Scope));
            };
            // `letI`/`haveI` share the grammar; the caller reads which from the node kind.
            let (plain, inlined) = if opaque {
                ("have", "haveI")
            } else {
                ("let", "letI")
            };
            if !matches!(keyword, Syntax::Atom { val, .. } if val == plain || val == inlined) {
                return Err(NatDefinitionElabError::UnexpectedSyntax {
                    expected: "local binding keyword",
                });
            }
            let config = expect_node(
                config,
                &parser_kind(&["Term", "letConfig"]),
                1,
                "let config",
            )?;
            expect_empty_null(&config[0], "empty let config")?;
            (
                declaration,
                separator,
                body,
                None,
                scope::simp::LocalAttributes::default(),
            )
        };
        let wrapper = expect_node(
            declaration,
            &parser_kind(&["Term", "letDecl"]),
            1,
            "let declaration",
        )?;
        let declaration = expect_node(
            &wrapper[0],
            &parser_kind(&["Term", "letIdDecl"]),
            5,
            "let binding",
        )?;
        let id = expect_node(
            &declaration[0],
            &parser_kind(&["Term", "letId"]),
            1,
            "let identifier",
        )?;
        let name = if let Syntax::Ident { val: name, .. } = &id[0] {
            name.clone()
        } else if !recursive && id[0].kind() == Some(&parser_kind(&["Term", "hole"])) {
            self.local_binder_name(None)?
        } else if !recursive {
            // The pin's letIdLhs uses hygieneInfo for every omitted name,
            // including `let : T := ...` and `letI : C := ...`.
            let hygiene = expect_node(
                &id[0],
                &Name::from_components(["hygieneInfo"]),
                1,
                "anonymous local binding hygiene",
            )?;
            if !matches!(&hygiene[0], Syntax::Ident { val, preresolved, .. } if val.is_anonymous() && preresolved.is_empty())
            {
                return Err(failure(SourceInferenceError::Scope));
            }
            Name::from_components(["this"])
        } else {
            return Err(failure(SourceInferenceError::Scope));
        };
        if name.is_anonymous() {
            return Err(NatDefinitionElabError::AnonymousReferenceName);
        }
        expect_null_args(&declaration[1], "local function parameters")?;
        let annotation = optional_type_syntax(&declaration[2])?;
        expect_atom(&declaration[3], ":=", "let assignment")?;
        if separator.kind() == Some(&Name::from_components(["null"])) {
            expect_empty_null(separator, "local declaration linebreak")?;
        } else {
            expect_atom(separator, ";", "let separator")?;
        }
        Ok(local_functions::Binding {
            name,
            identifier: &id[0],
            opaque,
            recursive,
            parameters: &declaration[1],
            annotation,
            value: &declaration[4],
            body,
            termination,
            attributes,
        })
    }

    fn sort_level(&mut self, term: &Typed) -> Result<Level, NatDefinitionElabError> {
        let type_ = self.whnf(&term.type_)?;
        let ExprNode::Sort { level } = type_.node() else {
            return Err(failure(SourceInferenceError::ExpectedType));
        };
        Ok(level.clone())
    }

    fn type_term(&mut self, syntax: &Syntax) -> Result<Expr, NatDefinitionElabError> {
        // Carry the sort into the term so implicit insertion happens while
        // annotation-local lets and their instance dictionaries remain in scope.
        let expected = self.type_expected()?;
        let term = self.term(syntax, Some(expected))?;
        self.sort_level(&term)?;
        Ok(term.value)
    }

    fn require_resolved(&self, terms: &[Expr]) -> Result<(), NatDefinitionElabError> {
        let mut holes = std::collections::HashSet::new();
        for term in terms {
            holes.extend(self.txn.mvars.collect_mvars(term));
        }
        if !holes.is_empty() {
            return Err(failure(SourceInferenceError::UnresolvedHoles {
                count: holes.len(),
            }));
        }
        if terms.iter().any(Expr::has_level_mvar) {
            return Err(failure(SourceInferenceError::UnresolvedUniverses));
        }
        Ok(())
    }

    /// Assign every universe metavariable still open in `term` a fresh parameter
    /// `u_1`, `u_2`, … in order of first occurrence (value, then type), returning the
    /// parameters.
    fn generalize_level_mvars(
        &mut self,
        term: &Typed,
    ) -> Result<Vec<Name>, NatDefinitionElabError> {
        self.resolve_instances(true)?;
        self.resume_postponed_eliminators(true)?;
        self.flush(true)?;
        let value = self.instantiate(&term.value)?;
        let type_ = self.instantiate(&term.type_)?;
        let mut order: Vec<LMVarId> = Vec::new();
        let mut exprs = vec![type_, value];
        while let Some(expr) = exprs.pop() {
            self.tick()?;
            if !expr.has_level_mvar() {
                continue;
            }
            let mut levels: Vec<Level> = Vec::new();
            match expr.node() {
                ExprNode::Sort { level } => levels.push(level.clone()),
                // Popped from the end: pushed in reverse so the first is seen first.
                ExprNode::Const { levels: args, .. } => levels.extend(args.iter().rev().cloned()),
                ExprNode::App { f, a } => {
                    exprs.push(a.clone());
                    exprs.push(f.clone());
                }
                ExprNode::Lam {
                    binder_type, body, ..
                }
                | ExprNode::ForallE {
                    binder_type, body, ..
                } => {
                    exprs.push(body.clone());
                    exprs.push(binder_type.clone());
                }
                ExprNode::LetE {
                    type_, value, body, ..
                } => {
                    exprs.push(body.clone());
                    exprs.push(value.clone());
                    exprs.push(type_.clone());
                }
                ExprNode::MData { expr, .. } | ExprNode::Proj { expr, .. } => {
                    exprs.push(expr.clone());
                }
                _ => {}
            }
            while let Some(level) = levels.pop() {
                match level.view() {
                    fln_core::level::LevelView::MVar(id) => {
                        if !order.contains(id) {
                            order.push(id.clone());
                        }
                    }
                    fln_core::level::LevelView::Succ(inner) => levels.push(inner.clone()),
                    fln_core::level::LevelView::Max(a, b)
                    | fln_core::level::LevelView::IMax(a, b) => {
                        levels.push(b.clone());
                        levels.push(a.clone());
                    }
                    _ => {}
                }
            }
        }
        let mut parameters = Vec::with_capacity(order.len());
        for (index, id) in order.into_iter().enumerate() {
            let parameter = Name::str(Name::anonymous(), format!("u_{}", index + 1));
            self.assign_level(id, Level::param(parameter.clone()))?;
            self.txn.universes.note_generalized(parameter.clone());
            parameters.push(parameter);
        }
        Ok(parameters)
    }

    fn finish(&mut self, term: Typed) -> Result<Typed, NatDefinitionElabError> {
        let term = self.finish_open_universes(term)?;
        self.require_resolved(&[term.value.clone(), term.type_.clone()])?;
        Ok(term)
    }

    /// `finish`, but a universe hole may remain for the enclosing declaration to generalize, as
    /// a record field's may under an auto-bound implicit (`α : Sort ?u`). A term hole may not.
    fn finish_open_universes(&mut self, term: Typed) -> Result<Typed, NatDefinitionElabError> {
        if let Some(error) = self.postponed_application_errors.first() {
            return Err(error.clone());
        }
        self.resolve_instances(true)?;
        self.resume_postponed_eliminators(true)?;
        self.flush(true)?;
        let value = self.instantiate(&term.value)?;
        let type_ = self.instantiate(&term.type_)?;
        self.require_resolved_terms(&[value.clone(), type_.clone()])?;
        Ok(Typed { value, type_ })
    }
}

fn optional_type_syntax(syntax: &Syntax) -> Result<Option<&Syntax>, NatDefinitionElabError> {
    let parts = expect_null_args(syntax, "optional type")?;
    if parts.is_empty() {
        return Ok(None);
    }
    let [annotation] = parts else {
        return Err(failure(SourceInferenceError::Scope));
    };
    let parts = expect_node(
        annotation,
        &parser_kind(&["Term", "typeSpec"]),
        2,
        "type ascription",
    )?;
    expect_atom(&parts[0], ":", "type ascription colon")?;
    Ok(Some(&parts[1]))
}

impl Context {
    fn bind_parameters(
        &mut self,
        syntax: &Syntax,
    ) -> Result<Vec<LocalDecl>, NatDefinitionElabError> {
        let mut parameters = Vec::new();
        for syntax in expect_null_args(syntax, "declaration binders")? {
            let binders = self.declaration_binder_views(syntax)?;
            for syntax in &binders {
                let Syntax::Node { kind, .. } = syntax else {
                    return Err(failure(SourceInferenceError::Scope));
                };
                if kind == &parser_kind(&["Term", "instBinder"]) {
                    let parts = expect_node(syntax, kind, 4, "instance binder")?;
                    expect_atom(&parts[0], "[", "instance binder opener")?;
                    expect_atom(&parts[3], "]", "instance binder closer")?;
                    let optional = expect_null_args(&parts[1], "optional instance name")?;
                    let scope = if optional.is_empty() {
                        self.header_scope()?
                    } else {
                        None
                    };
                    let user_name = match optional {
                        [] => self.fresh_inaccessible(&Name::from_components(["inst"]))?,
                        [Syntax::Ident { val, .. }, colon] => {
                            expect_atom(colon, ":", "instance name colon")?;
                            val.clone()
                        }
                        _ => return Err(failure(SourceInferenceError::Scope)),
                    };
                    let domain = self.type_term(&parts[2])?;
                    self.validate_instance_binder(&domain)?;
                    let id = FVarId(self.fresh_name()?);
                    self.record_header_name(&id, "inst", scope);
                    self.txn.lctx.add_param(
                        id.clone(),
                        user_name.clone(),
                        domain.clone(),
                        BinderInfo::InstImplicit,
                    );
                    parameters.push(self.txn.lctx.find(&id).expect("inserted parameter").clone());
                    continue;
                }
                let (style, open, close, arity) =
                    if kind == &parser_kind(&["Term", "implicitBinder"]) {
                        (BinderInfo::Implicit, "{", "}", 4)
                    } else if kind == &parser_kind(&["Term", "strictImplicitBinder"]) {
                        (BinderInfo::StrictImplicit, "⦃", "⦄", 4)
                    } else if kind == &parser_kind(&["Term", "explicitBinder"]) {
                        (BinderInfo::Default, "(", ")", 5)
                    } else {
                        return Err(failure(SourceInferenceError::Scope));
                    };
                let parts = expect_node(syntax, kind, arity, "typed binder")?;
                binders::expect_delimiter(&parts[0], open, "binder opener")?;
                binders::expect_delimiter(&parts[arity - 1], close, "binder closer")?;
                if style == BinderInfo::Default {
                    expect_empty_null(&parts[3], "absent binder default")?;
                }
                let names = expect_null_args(&parts[1], "binder names")?;
                if names.is_empty() {
                    return Err(failure(SourceInferenceError::Scope));
                }
                let type_parts = expect_null_args(&parts[2], "binder type")?;
                // `toBinderViews` gives every name its own copy of the type, elaborated after the
                // preceding names are bound: `(A B : Type _)` has two universe holes, and `{α β}`
                // two type holes, not one shared between them.
                let domain_of = |context: &mut Self| match type_parts {
                    [colon, type_syntax] => {
                        expect_atom(colon, ":", "binder type ascription")?;
                        if context.in_auto_bound_header {
                            let pre_binder = context.clone();
                            let saved_allow = context.allow_binder_postpone;
                            context.allow_binder_postpone = true;
                            context.binder_suspension = None;
                            let result = context.type_term(type_syntax);
                            context.allow_binder_postpone = saved_allow;
                            match result {
                                Ok(ty) => Ok(ty),
                                Err(problem) => {
                                    if let Some(blocker) = context.binder_suspension.take() {
                                        let spent = context.txn.budget.heartbeats_consumed;
                                        *context = pre_binder;
                                        context.txn.budget.heartbeats_consumed = spent;
                                        let sort = context.type_expected()?;
                                        let hole = context.hole(sort)?;
                                        let postponed = PostponedBinderType {
                                            hole: hole.clone(),
                                            syntax: type_syntax.clone(),
                                            lctx: context.txn.lctx.clone(),
                                            options: context.txn.options.clone(),
                                            source_scope: (*context.source_scope).clone(),
                                            blocker,
                                            problem,
                                        };
                                        context.postponed_binder_types.push(postponed);
                                        Ok(hole)
                                    } else {
                                        Err(problem)
                                    }
                                }
                            }
                        } else {
                            context.type_term(type_syntax)
                        }
                    }
                    // `{α}`: the pin elaborates an omitted binder type as a hole
                    // (`Lean/Elab/Binders.lean`, `mkHole`), which unification must fill.
                    [] => {
                        let hole = Syntax::node(
                            parser_kind(&["Term", "hole"]),
                            vec![Syntax::atom(fln_syntax::source::SourceInfo::None, "_")],
                        );
                        context.type_term(&hole)
                    }
                    _ => Err(failure(SourceInferenceError::ExpectedType)),
                };
                // Lean's toBinderViews expands the whole group of identifiers
                // before elaborating even the first copy of its domain.
                let mut scopes = self.header_hole_scopes(names)?;
                for name in names {
                    let domain = domain_of(self)?;
                    let mut scope = None;
                    let name = match name {
                        Syntax::Ident { val, .. } => val.clone(),
                        // `_` binds a name no source identifier spells, as an unnamed instance
                        // binder does above (the pin's `mkFreshIdent`).
                        Syntax::Node { kind, args, .. }
                            if kind == &parser_kind(&["Term", "hole"])
                                && matches!(args.as_slice(), [Syntax::Atom { val, .. }] if val == "_") =>
                        {
                            scope = scopes.next();
                            self.fresh_name()?
                        }
                        _ => return Err(failure(SourceInferenceError::Scope)),
                    };
                    let id = FVarId(self.fresh_name()?);
                    self.record_header_name(&id, "x", scope);
                    self.txn.lctx.add_param(id.clone(), name, domain, style);
                    parameters.push(self.txn.lctx.find(&id).expect("inserted parameter").clone());
                }
            }
        }
        Ok(parameters)
    }
}

/// The two checked predecessor views used by a module's public declaration. The
/// signature sees `public`; a hidden implementation sees `private`. Scope histories are
/// supplied separately because each anchors a different instance journal.
#[derive(Clone, Copy)]
pub struct TheoremWorlds<'a> {
    pub public: &'a Environment,
    pub private: &'a Environment,
    pub public_scope: &'a SourceScope,
    pub private_scope: &'a SourceScope,
}

/// Whether the parsed command is an ordinary named theorem declaration.
pub fn is_theorem(syntax: &Syntax) -> bool {
    matches!(syntax, Syntax::Node { kind, args, .. }
        if kind == &parser_kind(&["Command", "declaration"])
            && args.len() == 2
            && args[1].kind() == Some(&parser_kind(&["Command", "theorem"])))
}

/// Whether the parsed command is a named or anonymous instance declaration.
pub fn is_instance(syntax: &Syntax) -> bool {
    matches!(syntax, Syntax::Node { kind, args, .. }
        if kind == &parser_kind(&["Command", "declaration"])
            && args.len() == 2
            && args[1].kind() == Some(&parser_kind(&["Command", "instance"])))
}

enum GuardedRecoverySite<'a> {
    DecisionBody,
    DecisionBinding(BytePos),
    StructureBody,
    AnyBody(&'a dyn Fn(&NatDefinitionElabError) -> bool),
}

struct BodyRecovery<'a> {
    error: &'a mut Option<NatDefinitionElabError>,
    can_recover: &'a dyn Fn(&NatDefinitionElabError) -> bool,
}

fn is_guarded_decision_error(problem: &NatDefinitionElabError) -> bool {
    matches!(
        problem,
        NatDefinitionElabError::Inference(SourceInferenceError::Tactic(
            TacticError::NativeDecideFalse { .. }
                | TacticError::NativeDecideNoncomputable { .. }
                | TacticError::DecideFreeVariables { .. }
                | TacticError::DecideFalse { .. },
        ))
    )
}

/// Whether the guard supports recovery inside this declaration's body.
pub fn is_guarded_recovery_definition(syntax: &Syntax) -> bool {
    guarded_recovery_site(syntax).is_some()
}

fn guarded_recovery_site(syntax: &Syntax) -> Option<GuardedRecoverySite<'static>> {
    if let Ok([modifiers, definition]) = expect_node(
        syntax,
        &parser_kind(&["Command", "declaration"]),
        2,
        "declaration",
    ) && let Ok(modifiers) = expect_node(
        modifiers,
        &parser_kind(&["Command", "declModifiers"]),
        7,
        "definition modifiers",
    ) && modifiers[1..]
        .iter()
        .all(|modifier| expect_empty_null(modifier, "absent definition modifier").is_ok())
        && let Ok([_, _, _, value, _]) = expect_node(
            definition,
            &parser_kind(&["Command", "definition"]),
            5,
            "definition",
        )
        && value.kind() == Some(&parser_kind(&["Command", "whereStructInst"]))
    {
        return Some(GuardedRecoverySite::StructureBody);
    }
    guarded_decision_site(syntax)
}

fn guarded_decision_site(syntax: &Syntax) -> Option<GuardedRecoverySite<'static>> {
    fn theorem_body(syntax: &Syntax) -> Result<&Syntax, NatDefinitionElabError> {
        let command = expect_node(
            syntax,
            &parser_kind(&["Command", "declaration"]),
            2,
            "declaration",
        )?;
        let modifiers = expect_node(
            &command[0],
            &parser_kind(&["Command", "declModifiers"]),
            7,
            "theorem modifiers",
        )?;
        for modifier in &modifiers[1..] {
            expect_empty_null(modifier, "absent theorem modifier")?;
        }
        let theorem = expect_node(
            &command[1],
            &parser_kind(&["Command", "theorem"]),
            4,
            "theorem",
        )?;
        let value = expect_node(
            &theorem[3],
            &parser_kind(&["Command", "declValSimple"]),
            4,
            "theorem value",
        )?;
        let suffix = expect_node(
            &value[2],
            &parser_kind(&["Termination", "suffix"]),
            2,
            "termination suffix",
        )?;
        expect_empty_null(&suffix[0], "absent termination hint")?;
        expect_empty_null(&suffix[1], "absent decreasing proof")?;
        expect_empty_null(&value[3], "absent where clause")?;
        Ok(&value[1])
    }

    fn tactic_rows(syntax: &Syntax) -> Result<&[Syntax], NatDefinitionElabError> {
        let proof = expect_node(syntax, &parser_kind(&["Term", "byTactic"]), 2, "by proof")?;
        let sequence = expect_node(
            &proof[1],
            &parser_kind(&["Tactic", "tacticSeq"]),
            1,
            "tactic sequence",
        )?;
        let indented = expect_node(
            &sequence[0],
            &parser_kind(&["Tactic", "tacticSeq1Indented"]),
            1,
            "indented tactics",
        )?;
        let rows = expect_null_args(&indented[0], "tactic sequence rows")?;
        // A final semicolon belongs to this sequence, including when the next
        // outer tactic dedents out of a nested `by`. It introduces no tactic.
        match rows.split_last() {
            Some((Syntax::Atom { val, .. }, tactics)) if val == ";" => Ok(tactics),
            _ => Ok(rows),
        }
    }

    let is_decision = |tactic: &Syntax| {
        tactic.kind() == Some(&parser_kind(&["Tactic", "nativeDecide"]))
            || tactic.kind() == Some(&parser_kind(&["Tactic", "decide"]))
    };
    let rows = tactic_rows(theorem_body(syntax).ok()?).ok()?;
    if let [tactic] = rows
        && is_decision(tactic)
    {
        return Some(GuardedRecoverySite::DecisionBody);
    }
    // The tactic sequence stores its line breaks and semicolons between rows.
    // Leave the final instruction for the proof's continuation.
    let mut prefix = rows.iter().step_by(2);
    prefix.next_back()?;
    let have = parser_kind(&["Tactic", "tacticHave__"]);
    let let_ = parser_kind(&["Tactic", "tacticLet__"]);
    // Straight-line local bindings before the decision run normally. The
    // enclosing proof must still have a continuation after the failed binding.
    for instruction in prefix {
        if instruction.kind() == Some(&let_) {
            continue;
        }
        let parts = expect_node(instruction, &have, 3, "have tactic").ok()?;
        let (_, type_, value) = tactics::local_declaration(&parts[2], true).ok()?;
        if type_.is_some()
            && let Ok([tactic]) = tactic_rows(value)
            && is_decision(tactic)
        {
            let (start, _) = deprecated::syntax_span(tactic)?;
            return Some(GuardedRecoverySite::DecisionBinding(BytePos(start)));
        }
    }
    None
}

/// An untrusted instance candidate and the header-selected body visibility.
/// These flags grant no export authority: the module driver checks the actual
/// theorem or definition before constructing and admitting its interface.
#[derive(Debug)]
pub struct PublicInstance {
    pub declaration: Declaration,
    /// Checked predecessors of the instance, retained in its selected body world.
    pub auxiliary_declarations: Vec<Declaration>,
    pub auxiliary_visibility: AuxiliaryVisibility,
    /// Equation metadata for exposed match/recursive instances.
    pub equation_info: Option<equation_theorems::journal::Record>,
    /// Declared matchers applied by `declaration` (or its `_sunfold` helper).
    pub matchers: Vec<matcher::Matcher>,
    /// Pre-matcher compiled body, restored by `without_matchers` for hidden instances.
    pub compiled_value: Option<Expr>,
    /// Pre-matcher compiled `_sunfold` helper, restored by `without_matchers`.
    pub compiled_sunfold: Option<Box<DefinitionVal>>,
    /// Independently checked local helpers, kept in the selected body world.
    pub local_functions: Vec<Declaration>,
    /// Validated reducibility overrides declared on lifted local helpers.
    pub local_function_reducibilities: Vec<(Name, crate::reducibility::Reducibility)>,
    /// Captured equation metadata for lifted local helpers.
    pub local_function_equations: Vec<equation_theorems::journal::Record>,
    pub proof_valued: bool,
    pub hidden_body: bool,
    pub irreducible: bool,
    pub noncomputable: bool,
}

/// Elaborate a public instance once, choosing its body world from the resolved
/// header. Automatically exposed data and explicitly exposed proofs stay public;
/// `no_expose` selects the private body world for either kind.
/// Proof instances become theorems with frozen public types, as in the pin's
/// `addNonRecAux`; their body exposure does not change their declaration kind.
pub fn elaborate_public_instance(
    syntax: &Syntax,
    worlds: &TheoremWorlds<'_>,
    kernel: Budget,
) -> Result<PublicInstance, NatDefinitionElabError> {
    let mut context = Context::public_instance(syntax, worlds, kernel)?;
    context.allow_auxiliary_declarations = true;
    context.native = worlds.public_scope.native.clone();
    let declaration = definition_in_context(syntax, &mut context)?;
    let local_functions = context.lift_local_functions(&declaration)?;
    let local_function_reducibilities = context.take_local_function_reducibilities();
    let local_function_equations = context.take_local_function_equation_infos();
    let (matchers, compiled_value, compiled_sunfold) = context.take_matcher_effects();
    Ok(PublicInstance {
        auxiliary_declarations: std::mem::take(&mut context.auxiliary_declarations),
        auxiliary_visibility: std::mem::take(&mut context.auxiliary_visibility),
        equation_info: context.equation_info.take(),
        matchers,
        compiled_value,
        compiled_sunfold,
        local_functions,
        local_function_reducibilities,
        local_function_equations,
        proof_valued: matches!(&declaration, Declaration::Thm(_)),
        hidden_body: context.private_instance_body,
        irreducible: context.well_founded_definition,
        noncomputable: context.noncomputable_definition,
        declaration,
    })
}

/// Observe whether a complete public instance header selects a private
/// body. The syntax may contain a placeholder body: it is never elaborated.
/// This bounded query grants no declaration or export authority.
pub fn public_instance_header_is_hidden(
    syntax: &Syntax,
    environment: &Environment,
    kernel: Budget,
    scope: &SourceScope,
) -> Result<bool, NatDefinitionElabError> {
    let scope = scope.for_declaration(syntax)?;
    if !is_instance(syntax) || !scope.exports_declaration() {
        return Err(NatDefinitionElabError::UnexpectedSyntax {
            expected: "a public instance header in a module file",
        });
    }
    probe_header_visibility(syntax, environment, kernel, &scope)
}

fn probe_header_visibility(
    syntax: &Syntax,
    environment: &Environment,
    kernel: Budget,
    scope: &SourceScope,
) -> Result<bool, NatDefinitionElabError> {
    let mut context = Context::scoped(environment, kernel, scope)?;
    // There is no final candidate admission after a header-only query. Rigid
    // typing failures must be observed before revealing a private body context.
    context.attempt_depth = 1;
    context.declaration_header_probe = Some(false);
    match definition_in_context(syntax, &mut context) {
        Err(NatDefinitionElabError::Inference(SourceInferenceError::ObservationComplete)) => {
            context
                .declaration_header_probe
                .ok_or_else(|| failure(SourceInferenceError::Scope))
        }
        Err(error) => Err(error),
        Ok(_) => Err(failure(SourceInferenceError::Scope)),
    }
}

/// What the theorem `syntax` states: its name, universe parameters and type, as
/// [`scope::elaborate_definition_with_effects`] gives them for a proof that is right. The proof is
/// not looked at. This is for work ahead of the command loop. It grants no authority: a caller
/// that relies on the statement has to compare it with that of the admitted theorem.
///
/// An error also if the statement itself needs a matcher.
pub fn theorem_statement(
    syntax: &Syntax,
    environment: &Environment,
    kernel: Budget,
    scope: &SourceScope,
) -> Result<TheoremStatement, NatDefinitionElabError> {
    let scope = scope.for_declaration(syntax)?;
    let mut context = Context::scoped(environment, kernel, &scope)?;
    context.native = scope.native.clone();
    probe_statement(syntax, context)
}

/// [`theorem_statement`] of a public theorem of a `module` file, as [`elaborate_public_theorem`]
/// gives it.
pub fn public_theorem_statement(
    syntax: &Syntax,
    worlds: &TheoremWorlds<'_>,
    kernel: Budget,
) -> Result<TheoremStatement, NatDefinitionElabError> {
    let mut context = Context::public_theorem(syntax, worlds, kernel)?;
    context.native = worlds.public_scope.native.clone();
    probe_statement(syntax, context)
}

/// A theorem without its proof.
#[derive(Debug, Clone, PartialEq)]
pub struct TheoremStatement {
    pub base: ConstantVal,
    /// What the header itself declares, for the proof of a `by` in it say, as an
    /// [`ElaboratedDeclaration`] of the theorem has it.
    pub auxiliary_declarations: Vec<Declaration>,
    pub auxiliary_visibility: AuxiliaryVisibility,
}

fn probe_statement(
    syntax: &Syntax,
    mut context: Context,
) -> Result<TheoremStatement, NatDefinitionElabError> {
    context.allow_auxiliary_declarations = true;
    context.statement_probe = Some(None);
    match definition_in_context(syntax, &mut context) {
        Err(NatDefinitionElabError::Inference(SourceInferenceError::ObservationComplete)) => {}
        Err(error) => return Err(error),
        Ok(_) => return Err(failure(SourceInferenceError::Scope)),
    }
    let has_matchers = context
        .matcher_state
        .as_ref()
        .is_some_and(|state| !state.matchers.is_empty());
    let base = context
        .statement_probe
        .take()
        .flatten()
        .filter(|_| !has_matchers)
        .ok_or_else(|| failure(SourceInferenceError::Scope))?;
    Ok(TheoremStatement {
        base,
        auxiliary_declarations: std::mem::take(&mut context.auxiliary_declarations),
        auxiliary_visibility: std::mem::take(&mut context.auxiliary_visibility),
    })
}

/// Elaborate a public theorem's header and proof in their respective worlds.
/// This produces only untrusted candidates, never an exported assumption or
/// an environment successor. The proof and every named local helper must pass
/// separate ordinary admissions in the private world before publication.
pub fn elaborate_public_theorem(
    syntax: &Syntax,
    worlds: &TheoremWorlds<'_>,
    kernel: Budget,
) -> Result<ElaboratedDeclaration, NatDefinitionElabError> {
    let mut context = Context::public_theorem(syntax, worlds, kernel)?;
    context.allow_auxiliary_declarations = true;
    context.native = worlds.public_scope.native.clone();
    let declaration = definition_in_context(syntax, &mut context)?;
    let local_functions = context.lift_local_functions(&declaration)?;
    let local_function_reducibilities = context.take_local_function_reducibilities();
    let local_function_equations = context.take_local_function_equation_infos();
    Ok(ElaboratedDeclaration {
        declaration,
        auxiliary_declarations: std::mem::take(&mut context.auxiliary_declarations),
        auxiliary_visibility: std::mem::take(&mut context.auxiliary_visibility),
        equation_info: None,
        matchers: Vec::new(),
        compiled_value: None,
        compiled_sunfold: None,
        local_functions,
        local_function_reducibilities,
        local_function_equations,
        irreducible: false,
        noncomputable: context.noncomputable_definition,
    })
}

impl Context {
    // Both views start at the same immutable scope. Keep it off the worker
    // stack, including when a context is moved into a small-stack thread.
    // Auxiliary declarations can advance the two environments independently.
    fn retain_private_worlds(&mut self, worlds: &TheoremWorlds<'_>, hidden_body: bool) {
        let scope = std::sync::Arc::new(worlds.private_scope.clone());
        self.generated_name_environment = Some(worlds.private.clone());
        self.private_proof_body = hidden_body.then(|| (worlds.private.clone(), scope.clone()));
        self.private_decl_world = Some((worlds.private.clone(), scope));
    }

    fn public_theorem(
        syntax: &Syntax,
        worlds: &TheoremWorlds<'_>,
        kernel: Budget,
    ) -> Result<Self, NatDefinitionElabError> {
        let scope = worlds.public_scope.for_declaration(syntax)?;
        if !is_theorem(syntax) || !scope.exports_declaration() {
            return Err(NatDefinitionElabError::UnexpectedSyntax {
                expected: "a public theorem in a module file",
            });
        }
        let mut context = Self::scoped(worlds.public, kernel, &scope)?;
        context.retain_private_worlds(worlds, true);
        Ok(context)
    }

    fn public_instance(
        syntax: &Syntax,
        worlds: &TheoremWorlds<'_>,
        kernel: Budget,
    ) -> Result<Self, NatDefinitionElabError> {
        let scope = worlds.public_scope.for_declaration(syntax)?;
        if !is_instance(syntax) || !scope.exports_declaration() {
            return Err(NatDefinitionElabError::UnexpectedSyntax {
                expected: "a public instance in a module file",
            });
        }
        let mut context = Self::scoped(worlds.public, kernel, &scope)?;
        context.retain_private_worlds(worlds, true);
        Ok(context)
    }

    /// Close and retain the exact header before changing either name resolution
    /// or instance search. Header universes become rigid parameters here, as in
    /// the pin's `levelMVarToParamHeaders` / theorem signature publication.
    fn enter_public_theorem_proof(
        &mut self,
        name: &Name,
        parameters: &[LocalDecl],
        section_parameters: &[LocalDecl],
        expected: &Expr,
    ) -> Result<(), NatDefinitionElabError> {
        let signature =
            self.closed_theorem_header(name, parameters, section_parameters, expected)?;
        self.public_theorem_signature = Some(signature);
        self.enter_private_proof()
    }

    /// What a theorem with this header states.
    fn closed_theorem_header(
        &mut self,
        name: &Name,
        parameters: &[LocalDecl],
        section_parameters: &[LocalDecl],
        expected: &Expr,
    ) -> Result<ConstantVal, NatDefinitionElabError> {
        self.with_closed_local_function_header(|context| {
            let mut roots: Vec<_> = section_parameters
                .iter()
                .chain(parameters)
                .map(|local| local.type_.clone())
                .collect();
            roots.push(expected.clone());
            context.generalize_declaration_universes(&roots)?;
            let mut type_ = context.instantiate(expected)?;
            for local in section_parameters.iter().chain(parameters).rev() {
                context.tick()?;
                type_ = Expr::forall_e(
                    local.user_name.clone(),
                    context.instantiate(&local.type_)?,
                    type_
                        .abstract_fvar(&local.id, 0)
                        .map_err(|_| failure(SourceInferenceError::Scope))?,
                    local.binder_info,
                );
            }
            context.require_resolved(std::slice::from_ref(&type_))?;
            if type_.has_fvar() || type_.has_loose_bvars() {
                return Err(failure(SourceInferenceError::Scope));
            }
            let level_params = context.declaration_levels(std::slice::from_ref(&type_))?;
            Ok(ConstantVal {
                name: name.clone(),
                level_params,
                type_,
            })
        })
    }

    /// The type that is published for `type_` ([`Self::let_to_have`]), unless an option forbids it.
    fn published_type(
        &mut self,
        type_: Expr,
        level_params: &[Name],
    ) -> Result<Expr, NatDefinitionElabError> {
        let name = Name::from_components(["cleanup", "letToHave"]);
        if self.txn.options.get_bool(&name, true) {
            self.let_to_have(&type_, level_params)
        } else {
            Ok(type_)
        }
    }

    pub(in crate::source) fn clear_world_caches(&mut self) {
        self.registry_cache = crate::instances::RegistryCache::default();
        self.txn.registry_cache = self.registry_cache.clone();
        self.alias_cache = crate::aliases::AliasCache::default();
        self.protected_cache = crate::protected_names::ProtectedCache::default();
        self.auxiliary_cache = crate::aux_recursors::AuxRecursorCache::default();
        self.eliminator_tag_cache = crate::eliminator_tags::ElabAsElimCache::default();
    }

    fn backward_proofs_in_public(&self) -> bool {
        self.txn.options.get_bool(
            &Name::from_components(["backward", "proofsInPublic"]),
            false,
        )
    }

    fn enter_private_proof(&mut self) -> Result<(), NatDefinitionElabError> {
        let (mut environment, scope) =
            self.private_proof_body
                .take()
                .ok_or(NatDefinitionElabError::UnexpectedSyntax {
                    expected: "separate public and private predecessors for a hidden proof body",
                })?;
        let scope = std::sync::Arc::unwrap_or_clone(scope);
        // Carry forward any private-world auxiliaries already admitted during the
        // public signature (e.g. `by ...` proofs or `private_decl%` in headers).
        if let Some((priv_env, _)) = &self.private_decl_world {
            environment = priv_env.clone();
        }
        let existing: Vec<_> = self.auxiliary_declarations.clone();
        for decl in existing {
            if tactics::auxiliary::declaration_name(&decl)
                .is_some_and(|name| !environment.contains(name))
            {
                environment = self.admit_auxiliary_into_env(&environment, decl)?;
            }
        }
        self.txn.env = scope
            .local_reducibility
            .environment(&environment)
            .map_err(|error| {
                failure(SourceInferenceError::Unification(Box::new(
                    UnificationError::Reducibility(error),
                )))
            })?;
        self.source_scope.instance_scopes = scope.instance_scopes;
        self.source_scope.symm_scopes = scope.symm_scopes;
        self.source_scope.ext_scopes = scope.ext_scopes;
        self.source_scope.custom_eliminator_scopes = scope.custom_eliminator_scopes;
        self.source_scope.named_simp = scope.named_simp;
        self.source_scope.local_reducibility = scope.local_reducibility;
        // Compiler availability is bound to the exact predecessor alongside
        // its declaration and metadata identities. Keep the public declaration
        // policy, but use the private world's provider once its body is entered.
        self.source_scope.computability = scope.computability;
        self.private_auxiliary_declarations = true;
        if self.allow_auxiliary_declarations {
            self.native = scope.native;
        }
        self.clear_world_caches();
        Ok(())
    }
}

pub(super) fn definition(
    syntax: &Syntax,
    environment: &Environment,
    kernel: Budget,
) -> Result<Declaration, NatDefinitionElabError> {
    definition_scoped(syntax, environment, kernel, &SourceScope::default())
}

/// Visibility overrides for auxiliary declarations produced inside a public
/// declaration body (`private_decl%`). Ordinary auxiliaries belong to neither
/// set and are checked in full in both public and private worlds.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct AuxiliaryVisibility {
    /// Safe Syntax quotations created in declaration headers. Their full
    /// checked data accompanies the public type even when the owner hides its
    /// implementation; ordinary body auxiliaries do not receive this marker.
    pub header_quotations: std::collections::HashSet<Name>,
    /// Auxiliaries synthesized by `private_decl%`: checked in full in the
    /// private world and exposed only as checked public `Axiom` signatures.
    pub private_bridge: std::collections::HashSet<Name>,
    /// Data `private_decl%` auxiliaries already verified computable in the
    /// private world before switching back to the public world's `Axiom` view.
    pub computable_private_bridge: std::collections::HashSet<Name>,
    /// Nested auxiliaries synthesized while elaborating inside `private_decl%`:
    /// checked and retained strictly in the private world.
    pub private_only: std::collections::HashSet<Name>,
    /// Local functions justified by well-founded recursion. An exposed owner calls them
    /// by name, so its public view needs their checked definitions, not just signatures.
    pub local_definitions: std::collections::HashSet<Name>,
}

/// An untrusted source candidate and the effects selected by its successful
/// elaboration. Effects are installed only after ordinary declaration admission;
/// neither this value nor its flags grant publication authority.
#[derive(Debug, Clone, PartialEq)]
pub struct ElaboratedDeclaration {
    pub declaration: Declaration,
    /// Auxiliary theorems and native-evaluation axioms, in dependency order.
    /// The owner cites them, so callers must admit each through both checkers
    /// before the owner, retaining the whole command as one atomic transition.
    pub auxiliary_declarations: Vec<Declaration>,
    pub auxiliary_visibility: AuxiliaryVisibility,
    /// The root `match` of a definition by pattern matching, for its equation theorems: the
    /// caller records it with the admitted definition (`equation_theorems::journal::push`).
    pub equation_info: Option<equation_theorems::journal::Record>,
    /// The matchers `declaration` (or its `_sunfold`) applies, in order. The caller admits each,
    /// through both checkers, before it, and records its information (`matcher::journal::push`).
    pub matchers: Vec<matcher::Matcher>,
    /// With matchers, the definition's value as this engine compiles a `match`, for a
    /// caller that cannot admit them first ([`ElaboratedDeclaration::without_matchers`]).
    pub compiled_value: Option<Expr>,
    /// With matchers on a structurally recursive definition, the recursor-compiled `_sunfold`
    /// fallback for [`ElaboratedDeclaration::without_matchers`].
    pub compiled_sunfold: Option<Box<DefinitionVal>>,
    /// Closed local recursive helpers. They grant no authority: callers must
    /// admit every helper and the owner atomically through both checkers.
    pub local_functions: Vec<Declaration>,
    /// Validated reducibility overrides declared on lifted local helpers.
    pub local_function_reducibilities: Vec<(Name, crate::reducibility::Reducibility)>,
    /// Captured equation metadata for lifted local helpers.
    pub local_function_equations: Vec<equation_theorems::journal::Record>,
    /// The definition actually used well-founded lowering. A source spelling or
    /// a body mentioning `WellFounded.Nat.fix` does not set this effect.
    pub irreducible: bool,
    /// An actual supported code-generation refusal suppressed by the enclosing
    /// noncomputable section, not merely the presence of that section.
    pub noncomputable: bool,
}

impl ElaboratedDeclaration {
    /// The declaration as this engine compiles a `match`, without the matchers its value
    /// (or `_sunfold`) would otherwise apply: for a caller with no place to admit them first.
    pub fn without_matchers(mut self) -> Self {
        if let (Some(value), Declaration::Defn(definition)) =
            (self.compiled_value.take(), &mut self.declaration)
        {
            definition.value = value;
        }
        if let Some(sunfold) = self.compiled_sunfold.take() {
            let sunfold = *sunfold;
            for helper in &mut self.local_functions {
                if let Declaration::Defn(existing) = helper
                    && existing.base.name == sunfold.base.name
                {
                    *existing = sunfold;
                    break;
                }
            }
        }
        self.matchers.clear();
        self
    }
}

fn definition_scoped(
    syntax: &Syntax,
    environment: &Environment,
    kernel: Budget,
    scope: &SourceScope,
) -> Result<Declaration, NatDefinitionElabError> {
    // The declaration alone is returned, so no auxiliary effect may be added.
    definition_scoped_elaboration(syntax, environment, kernel, scope, false, None)
        .map(|elaborated| elaborated.declaration)
}

fn definition_scoped_with_effects(
    syntax: &Syntax,
    environment: &Environment,
    kernel: Budget,
    scope: &SourceScope,
) -> Result<ElaboratedDeclaration, NatDefinitionElabError> {
    // The result carries every auxiliary candidate on to ordinary admission.
    definition_scoped_elaboration(syntax, environment, kernel, scope, true, None)
}

/// Elaborate a guarded declaration, returning its recovered body diagnostic
/// alongside the candidate with the synthetic `sorryAx` term.
/// The caller compares the diagnostic and admits the candidate normally.
pub fn elaborate_guarded_recovery_definition(
    syntax: &Syntax,
    environment: &Environment,
    kernel: Budget,
    scope: &SourceScope,
) -> Result<(ElaboratedDeclaration, Option<NatDefinitionElabError>), NatDefinitionElabError> {
    let Some(site) = guarded_recovery_site(syntax).filter(|_| !scope.exports_declaration()) else {
        return Err(NatDefinitionElabError::UnexpectedSyntax {
            expected: "a supported local declaration for guarded body recovery",
        });
    };
    let mut recovered = None;
    let elaborated = definition_scoped_elaboration(
        syntax,
        environment,
        kernel,
        scope,
        true,
        Some((site, &mut recovered)),
    )?;
    Ok((elaborated, recovered))
}

/// Elaborate a declaration with Lean-door `sorryAx` body recovery (bead
/// `fln-dqu8`): when the header type checks cleanly and the body fails with an
/// error admitted by `can_recover`, substitute a synthetic `sorryAx` placeholder
/// so subsequent declarations and queries referencing this constant can still
/// elaborate. If recovery or post-body finalization fails, the original body
/// error is returned unchanged so nonanswers and diagnostics are never masked.
pub fn elaborate_definition_with_body_recovery(
    syntax: &Syntax,
    environment: &Environment,
    kernel: Budget,
    scope: &SourceScope,
    can_recover: impl Fn(&NatDefinitionElabError) -> bool,
) -> Result<(ElaboratedDeclaration, Option<NatDefinitionElabError>), NatDefinitionElabError> {
    let mut recovered = None;
    match definition_scoped_elaboration(
        syntax,
        environment,
        kernel,
        scope,
        true,
        Some((GuardedRecoverySite::AnyBody(&can_recover), &mut recovered)),
    ) {
        Ok(elaborated) => Ok((elaborated, recovered)),
        Err(error) => Err(recovered.unwrap_or(error)),
    }
}

fn definition_scoped_elaboration(
    syntax: &Syntax,
    environment: &Environment,
    kernel: Budget,
    scope: &SourceScope,
    native: bool,
    recovery: Option<(GuardedRecoverySite<'_>, &mut Option<NatDefinitionElabError>)>,
) -> Result<ElaboratedDeclaration, NatDefinitionElabError> {
    let scope = scope.for_declaration(syntax)?;
    let mut context = Context::scoped(environment, kernel, &scope)?;
    context.allow_auxiliary_declarations = native;
    context.allow_inline_matchers = native
        && !(context.source_scope.exports_declaration()
            && !context.source_scope.expose_definitions);
    if native {
        context.native = scope.native.clone();
    }
    let declaration = match recovery {
        Some((GuardedRecoverySite::DecisionBody, recovered)) => definition_in_context_named(
            syntax,
            &mut context,
            None,
            Some(BodyRecovery {
                error: recovered,
                can_recover: &is_guarded_decision_error,
            }),
        )?,
        Some((GuardedRecoverySite::AnyBody(can_recover), recovered)) => {
            definition_in_context_named(
                syntax,
                &mut context,
                None,
                Some(BodyRecovery {
                    error: recovered,
                    can_recover,
                }),
            )?
        }
        Some((GuardedRecoverySite::DecisionBinding(at), recovered)) => {
            context.guarded_binding_decision = Some(GuardedBindingDecision::Pending(at));
            let declaration = definition_in_context_named(syntax, &mut context, None, None)?;
            if let Some(GuardedBindingDecision::Recovered(problem)) =
                context.guarded_binding_decision.take()
            {
                *recovered = Some(*problem);
            }
            declaration
        }
        Some((GuardedRecoverySite::StructureBody, recovered)) => {
            recover_structure_instance(syntax, &mut context, recovered)?
        }
        None => definition_in_context_named(syntax, &mut context, None, None)?,
    };
    let local_functions = context.lift_local_functions(&declaration)?;
    let local_function_reducibilities = context.take_local_function_reducibilities();
    let local_function_equations = context.take_local_function_equation_infos();
    let (matchers, compiled_value, compiled_sunfold) = context.take_matcher_effects();
    Ok(ElaboratedDeclaration {
        declaration,
        auxiliary_declarations: std::mem::take(&mut context.auxiliary_declarations),
        auxiliary_visibility: std::mem::take(&mut context.auxiliary_visibility),
        equation_info: context.equation_info.take(),
        matchers,
        compiled_value,
        compiled_sunfold,
        local_functions,
        local_function_reducibilities,
        local_function_equations,
        irreducible: context.well_founded_definition,
        noncomputable: context.noncomputable_definition,
    })
}

fn recover_structure_instance(
    syntax: &Syntax,
    context: &mut Context,
    recovered: &mut Option<NatDefinitionElabError>,
) -> Result<Declaration, NatDefinitionElabError> {
    // Neither pass can execute native tactics. Replay may repeat elaboration
    // but must never repeat native output or effects.
    context.native = None;
    let before = context.clone();
    context.guarded_instance = Some(GuardedInstanceRecovery {
        target: None,
        in_body: false,
    });
    let problem = match definition_in_context_named(syntax, context, None, None) {
        Ok(declaration) => return Ok(declaration),
        Err(problem) => problem,
    };
    let NatDefinitionElabError::Inference(SourceInferenceError::InstanceSynthesisRequired(Some(
        failure,
    ))) = &problem
    else {
        return Err(problem);
    };
    let Some(target) = failure.recovery_goal.clone() else {
        return Err(problem);
    };
    // Retry only the dictionary whose definitive failure escaped the first
    // pass. Speculative candidates still see their ordinary search failures.
    let spent = context.txn.budget.heartbeats_consumed;
    *context = before;
    context.txn.budget.heartbeats_consumed = spent;
    context.guarded_instance = Some(GuardedInstanceRecovery {
        target: Some(target),
        in_body: false,
    });
    let declaration = definition_in_context_named(syntax, context, None, None)?;
    if context
        .guarded_instance
        .take()
        .is_none_or(|recovery| recovery.target.is_some())
    {
        return Err(problem);
    }
    *recovered = Some(problem);
    Ok(declaration)
}

/// The pin's `checkValidAutoBoundImplicitName` (Lean/Elab/AutoBound.lean): only
/// nonempty atomic names without macro scopes are eligible. With both options
/// at their defaults, any such unknown header name may become an implicit.
/// `relaxedAutoImplicit := false` restricts it to one character followed only
/// by digits, subscripts, `_` or `'` (`isSubScriptAlnum`, Init/Meta/Defs.lean).
/// Existing constants are resolved before this test; inference and ordinary
/// admission still determine whether the resulting complete telescope is valid.
fn is_strict_auto_bound_name(spelled: &str) -> bool {
    let subscript = |c: char| {
        let c = u32::from(c);
        (0x2080..=0x2089).contains(&c)
            || (0x2090..=0x209c).contains(&c)
            || (0x1d62..=0x1d6a).contains(&c)
            || c == 0x2c7c
    };
    let mut chars = spelled.chars();
    chars.next().is_some()
        && chars.all(|c| c.is_ascii_digit() || subscript(c) || c == '_' || c == '\'')
}

fn auto_bound_name(name: &Name, options: &KVMap) -> bool {
    if !options.get_bool(&Name::from_components(["autoImplicit"]), true)
        || name.has_macro_scopes()
        || !name.parent().is_anonymous()
    {
        return false;
    }
    let LeafView::Str(spelled) = name.leaf_view() else {
        return false;
    };
    if spelled.is_empty() {
        return false;
    }
    if options.get_bool(&Name::from_components(["relaxedAutoImplicit"]), true) {
        return true;
    }
    is_strict_auto_bound_name(spelled)
}

fn auto_bound_refusal_note(name: &Name, options: &KVMap) -> Option<UnknownIdentifierNote> {
    if name.has_macro_scopes() || !name.parent().is_anonymous() {
        return None;
    }
    let LeafView::Str(spelled) = name.leaf_view() else {
        return None;
    };
    if spelled.is_empty() {
        return None;
    }
    if !options.get_bool(&Name::from_components(["autoImplicit"]), true) {
        return Some(UnknownIdentifierNote::AutoImplicitDisabled);
    }
    if !options.get_bool(&Name::from_components(["relaxedAutoImplicit"]), true)
        && !is_strict_auto_bound_name(spelled)
    {
        return Some(UnknownIdentifierNote::RelaxedAutoImplicitDisabled);
    }
    None
}

impl Context {
    /// `throwUnknownIdWithSuggestions` checks the complete module world before
    /// auto-binding an unknown name in an exported header (Lean/Elab/App.lean:
    /// 1961-1965). A unique private resolution is a scope error, not a new
    /// implicit parameter. Keep the current namespace/open policy; a private
    /// declaration with the same short name elsewhere is not enough, and an
    /// ambiguous private lookup does not trigger the pin's singleton guard.
    fn auto_bound_private_note(
        &mut self,
        name: &Name,
    ) -> Result<Option<UnknownIdentifierNote>, NatDefinitionElabError> {
        if !self.source_scope.exports_declaration() {
            return Ok(None);
        }
        let Some(environment) = self.auto_bound_private_names.as_ref().or_else(|| {
            self.private_decl_world
                .as_ref()
                .map(|(environment, _)| environment)
        }) else {
            return Ok(None);
        };
        let environment = environment.clone();
        for _ in 0..self
            .source_scope
            .opened
            .len()
            .saturating_add(
                scope::components(&self.source_scope.namespace)
                    .map_err(|error| failure(SourceInferenceError::NameScope(error)))?
                    .len(),
            )
            .saturating_add(1)
            .saturating_mul(self.source_scope.import_all_modules.len().saturating_add(1))
        {
            self.tick()?;
        }
        let aliases = self
            .alias_cache
            .read(&environment)
            .map_err(|_| failure(SourceInferenceError::Scope))?;
        let protected = self
            .protected_cache
            .read(&environment)
            .map_err(|_| failure(SourceInferenceError::Scope))?;
        match self.source_scope.resolve_with_aliases(
            name,
            |candidate| {
                environment.contains(candidate)
                    || equation_theorems::target(&environment, candidate).is_some()
                    || tactics::fun_ind_target(&environment, candidate).is_some()
            },
            &aliases,
            &protected,
        ) {
            Ok(Some(resolved)) => {
                if !SourceScope::is_private_name(&resolved)
                    && let Some(imports) = &self.source_scope.private_imports
                    && let Some(module) = (imports.0)(&resolved)
                {
                    return Ok(Some(UnknownIdentifierNote::PrivatelyImported { module }));
                }
                let imported_from = SourceScope::private_module_of(&resolved)
                    .filter(|module| Some(module) != self.source_scope.private_identity());
                Ok(Some(UnknownIdentifierNote::PrivateDeclaration {
                    imported_from,
                }))
            }
            Ok(None) | Err(scope::ScopeError::Ambiguous(..)) => Ok(None),
            Err(error) => Err(failure(SourceInferenceError::NameScope(error))),
        }
    }

    fn defer_postponed_tactic(
        &mut self,
        syntax: &Syntax,
        target: Expr,
    ) -> Result<Typed, NatDefinitionElabError> {
        let locals = self.txn.lctx.decls().to_vec();
        let base_len = self
            .postponed_tactic_base_lctx
            .unwrap_or(0)
            .min(locals.len());
        let (base_decls, abstracted_decls) = locals.split_at(base_len);
        let mut base_lctx = LocalContext::new();
        for local in base_decls {
            self.tick()?;
            if let Some(value) = &local.value {
                base_lctx.add_let(
                    local.id.clone(),
                    local.user_name.clone(),
                    local.type_.clone(),
                    value.clone(),
                );
            } else {
                base_lctx.add_param(
                    local.id.clone(),
                    local.user_name.clone(),
                    local.type_.clone(),
                    local.binder_info,
                );
            }
        }
        let mut closed_type = target.clone();
        for local in abstracted_decls.iter().rev() {
            self.tick()?;
            closed_type = closed_type
                .abstract_fvar(&local.id, 0)
                .map_err(|_| failure(SourceInferenceError::Scope))?;
            closed_type = if let Some(value) = &local.value {
                Expr::let_e(
                    local.user_name.clone(),
                    local.type_.clone(),
                    value.clone(),
                    closed_type,
                    false,
                )
            } else {
                Expr::forall_e(
                    local.user_name.clone(),
                    local.type_.clone(),
                    closed_type,
                    local.binder_info,
                )
            };
        }
        let name = self.fresh_name()?;
        let id = MVarId(name.clone());
        self.txn.mvars.declare(
            id.clone(),
            name,
            closed_type,
            base_lctx,
            MetavarKind::SyntheticOpaque,
            0,
            None,
        );
        let mut hole = Expr::mvar(id.clone());
        for local in abstracted_decls {
            self.tick()?;
            if local.value.is_none() {
                hole = Expr::app(hole, Expr::fvar(local.id.clone()));
            }
        }
        let postponed = PostponedTactic {
            id,
            target: target.clone(),
            lctx: self.txn.lctx.clone(),
            introduced: abstracted_decls.to_vec(),
            options: self.txn.options.clone(),
            syntax: syntax.clone(),
            tactic_macro_terms: self.tactic_macro_terms,
        };
        self.postponed_tactics.push(postponed);
        Ok(Typed {
            value: hole,
            type_: target,
        })
    }

    fn current_lctx_has_open_expr_mvar(&mut self) -> Result<bool, NatDefinitionElabError> {
        let mut exprs = Vec::new();
        for local in self.txn.lctx.decls() {
            if local.type_.has_expr_mvar() {
                exprs.push(local.type_.clone());
            }
            if let Some(val) = &local.value
                && val.has_expr_mvar()
            {
                exprs.push(val.clone());
            }
        }
        for expr in exprs {
            if self.instantiate(&expr)?.has_expr_mvar() {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn lctx_has_open_expr_mvar(
        &mut self,
        lctx: &LocalContext,
    ) -> Result<bool, NatDefinitionElabError> {
        for local in lctx.decls() {
            if local.type_.has_expr_mvar() && self.instantiate(&local.type_)?.has_expr_mvar() {
                return Ok(true);
            }
            if let Some(val) = &local.value
                && val.has_expr_mvar()
                && self.instantiate(val)?.has_expr_mvar()
            {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn instantiate_lctx(
        &mut self,
        lctx: LocalContext,
    ) -> Result<LocalContext, NatDefinitionElabError> {
        let mut needs_inst = false;
        for local in lctx.decls() {
            if local.type_.has_expr_mvar()
                || local.type_.has_level_mvar()
                || local
                    .value
                    .as_ref()
                    .is_some_and(|v| v.has_expr_mvar() || v.has_level_mvar())
            {
                needs_inst = true;
                break;
            }
        }
        if !needs_inst {
            return Ok(lctx);
        }
        let mut rebuilt = LocalContext::new();
        for local in lctx.decls() {
            self.tick()?;
            let type_ = self.instantiate(&local.type_)?;
            if let Some(val) = &local.value {
                let val = self.instantiate(val)?;
                rebuilt.add_let(local.id.clone(), local.user_name.clone(), type_, val);
            } else {
                rebuilt.add_param(
                    local.id.clone(),
                    local.user_name.clone(),
                    type_,
                    local.binder_info,
                );
            }
        }
        Ok(rebuilt)
    }

    fn resume_postponed_tactics_from(
        &mut self,
        start: usize,
        force: bool,
    ) -> Result<bool, NatDefinitionElabError> {
        if start >= self.postponed_tactics.len() {
            return Ok(false);
        }
        let pending = self.postponed_tactics.split_off(start);
        let mut waiting = Vec::new();
        let mut progressed = false;
        for record in pending {
            self.tick()?;
            if self.txn.mvars.is_assigned(&record.id) {
                continue;
            }
            let target = self.instantiate(&record.target)?;
            if !force && (target.has_expr_mvar() || self.lctx_has_open_expr_mvar(&record.lctx)?) {
                waiting.push(record);
                continue;
            }
            let instantiated_lctx = self.instantiate_lctx(record.lctx)?;
            let saved_lctx = std::mem::replace(&mut self.txn.lctx, instantiated_lctx);
            let saved_options = std::mem::replace(&mut self.txn.options, record.options);
            let saved_macro_terms =
                std::mem::replace(&mut self.tactic_macro_terms, record.tactic_macro_terms);
            let saved_postpone = std::mem::replace(&mut self.postpone_simpa_tactics, 0);
            let saved_postpone_lctx = self.postpone_simpa_lctx_len.take();
            let saved_forcing = std::mem::replace(&mut self.forcing_postponed_tactic, true);
            let result = (|| {
                let term = self.term(&record.syntax, Some(target))?;
                self.resolve_instances(false)?;
                self.flush(false)?;
                let mut value = self.instantiate(&term.value)?;
                for local in record.introduced.into_iter().rev() {
                    self.tick()?;
                    let domain = self.instantiate(&local.type_)?;
                    value = value
                        .abstract_fvar(&local.id, 0)
                        .map_err(|_| failure(SourceInferenceError::Scope))?;
                    value = if let Some(local_value) = local.value {
                        Expr::let_e(
                            local.user_name,
                            domain,
                            self.instantiate(&local_value)?,
                            value,
                            false,
                        )
                    } else {
                        Expr::lam(local.user_name, domain, value, local.binder_info)
                    };
                }
                self.txn
                    .assign_mvar(
                        record.id,
                        value,
                        AssignmentJustification::Tactic {
                            tactic_name: Name::from_components(["native_source_proof"]),
                        },
                    )
                    .map_err(|error| {
                        failure(SourceInferenceError::Unification(Box::new(
                            UnificationError::Metavariable(error),
                        )))
                    })?;
                Ok(())
            })();
            self.txn.lctx = saved_lctx;
            self.txn.options = saved_options;
            self.tactic_macro_terms = saved_macro_terms;
            self.postpone_simpa_tactics = saved_postpone;
            self.postpone_simpa_lctx_len = saved_postpone_lctx;
            self.forcing_postponed_tactic = saved_forcing;
            result?;
            progressed = true;
        }
        self.postponed_tactics.extend(waiting);
        Ok(progressed)
    }

    fn resume_postponed_binder_types(&mut self) -> Result<(), NatDefinitionElabError> {
        while !self.postponed_binder_types.is_empty() {
            self.tick()?;
            self.resolve_instances(false)?;
            self.flush(false)?;
            let records = std::mem::take(&mut self.postponed_binder_types);
            let mut still_pending = Vec::new();
            let mut progressed = false;
            for record in records {
                self.tick()?;
                let saved_lctx = std::mem::replace(&mut self.txn.lctx, record.lctx.clone());
                let saved_options =
                    std::mem::replace(&mut self.txn.options, record.options.clone());
                let saved_scope =
                    std::mem::replace(&mut *self.source_scope, record.source_scope.clone());
                let saved_allow = self.allow_binder_postpone;
                self.allow_binder_postpone = true;
                self.binder_suspension = None;
                let pre = self.clone();
                let result = self.type_term(&record.syntax);
                self.allow_binder_postpone = saved_allow;
                match result {
                    Ok(ty) => {
                        self.txn.lctx = saved_lctx;
                        self.txn.options = saved_options;
                        *self.source_scope = saved_scope;
                        self.constrain(&record.hole, &ty)?;
                        progressed = true;
                    }
                    Err(err) => {
                        let suspended = self.binder_suspension.take();
                        if let Some(new_blocker) = suspended {
                            let spent = self.txn.budget.heartbeats_consumed;
                            *self = pre;
                            self.txn.budget.heartbeats_consumed = spent;
                            self.txn.lctx = saved_lctx;
                            self.txn.options = saved_options;
                            *self.source_scope = saved_scope;
                            still_pending.push(PostponedBinderType {
                                blocker: new_blocker,
                                problem: err,
                                ..record
                            });
                        } else {
                            self.txn.lctx = saved_lctx;
                            self.txn.options = saved_options;
                            *self.source_scope = saved_scope;
                            return Err(err);
                        }
                    }
                }
            }
            if still_pending.is_empty() {
                break;
            }
            if !progressed {
                self.resolve_instances(false)?;
                self.flush(false)?;
                let any_unblocked = still_pending
                    .iter()
                    .any(|r| self.txn.mvars.is_assigned(&r.blocker));
                if !any_unblocked {
                    return Err(still_pending.remove(0).problem);
                }
            }
            self.postponed_binder_types = still_pending;
        }
        Ok(())
    }

    fn can_defer_dotted_auto_implicit(
        &mut self,
        raw_name: &Name,
        missing: &Name,
    ) -> Result<bool, NatDefinitionElabError> {
        if scope::is_root_qualified(raw_name)
            || raw_name.has_macro_scopes()
            || missing.has_macro_scopes()
            || missing.parent().is_anonymous()
        {
            return Ok(false);
        }
        let mut root = missing.clone();
        while !root.parent().is_anonymous() {
            self.tick()?;
            root = root.parent().clone();
        }
        Ok(auto_bound_name(&root, &self.txn.options)
            && !self.auto_bound_own_names.contains(&root)
            && self.txn.lctx.find_by_user_name(&root).is_none()
            && self.auto_bound_private_note(&root)?.is_none())
    }

    fn header_deferred_placeholder(
        &mut self,
        expected: Option<&Expr>,
    ) -> Result<Typed, NatDefinitionElabError> {
        let type_ = match expected {
            Some(ty) => ty.clone(),
            None => {
                let sort = self.type_expected()?;
                self.hole(sort)?
            }
        };
        let value = self.hole(type_.clone())?;
        if let ExprNode::MVar { id } = value.node() {
            self.header_deferred_holes.push(id.clone());
        }
        Ok(Typed { value, type_ })
    }

    fn is_header_deferred_placeholder(&self, expr: &Expr) -> bool {
        self.in_auto_bound_header
            && matches!(expr.node(), ExprNode::MVar { id } if self.header_deferred_holes.contains(id))
    }

    /// The pin's `withAutoBoundImplicit` (Lean/Elab/Term/TermElabM.lean:1932-1955) around a header's
    /// binders and type: an unknown name `auto_bound_name` admits, other than `own_names`, restores
    /// the state from before the attempt, becomes an implicit local of a fresh type, and `elaborate`
    /// runs again. Returns those locals, in order (they precede whatever `elaborate` binds), and its
    /// result. The pin's `addAutoBoundImplicits` refusal of an auto whose type mentions a written
    /// binder is `refuse_auto_bound_dependencies`.
    pub(super) fn with_auto_bound_implicits<T>(
        &mut self,
        own_names: &[Name],
        mut elaborate: impl FnMut(&mut Self) -> Result<T, NatDefinitionElabError>,
    ) -> Result<(Vec<LocalDecl>, T), NatDefinitionElabError> {
        let saved_in_header = self.in_auto_bound_header;
        let saved_own_names = std::mem::replace(&mut self.auto_bound_own_names, own_names.to_vec());
        let saved_deferred_error = self.header_deferred_error.take();
        let saved_deferred_holes = std::mem::take(&mut self.header_deferred_holes);
        let saved_postponed = std::mem::take(&mut self.postponed_binder_types);
        self.in_auto_bound_header = true;
        let result = (|| {
            let mut state = self.clone();
            let mut autos: Vec<LocalDecl> = Vec::new();
            loop {
                self.header_deferred_error = None;
                self.header_deferred_holes.clear();
                let attempt = elaborate(self).and_then(|value| {
                    if let Some(deferred) = self.header_deferred_error.take() {
                        return Err(deferred);
                    }
                    if !self.postponed_binder_types.is_empty() {
                        self.resume_postponed_binder_types()?;
                    }
                    Ok(value)
                });
                match attempt {
                    Err(NatDefinitionElabError::Inference(
                        error @ (SourceInferenceError::UnknownConstant(_)
                        | SourceInferenceError::UnknownConstantAt { .. }),
                    )) => {
                        let (found, offset, existing_note) = match error {
                            SourceInferenceError::UnknownConstant(name) => (name, None, None),
                            SourceInferenceError::UnknownConstantAt { name, offset, note } => {
                                (name, offset, note)
                            }
                            _ => unreachable!(),
                        };
                        let note = match existing_note {
                            Some(
                                UnknownIdentifierNote::PrivateDeclaration { .. }
                                | UnknownIdentifierNote::PrivatelyImported { .. },
                            ) => existing_note,
                            _ => self.auto_bound_private_note(&found)?.or(existing_note),
                        };
                        let local = own_names.contains(&found)
                            || autos.iter().any(|auto| auto.user_name == found);
                        if local
                            || matches!(
                                note,
                                Some(
                                    UnknownIdentifierNote::PrivateDeclaration { .. }
                                        | UnknownIdentifierNote::PrivatelyImported { .. }
                                )
                            )
                            || !auto_bound_name(&found, &self.txn.options)
                        {
                            if let Some(deferred) = self.header_deferred_error.take() {
                                return Err(deferred);
                            }
                            let note = if local {
                                note
                            } else {
                                note.or_else(|| auto_bound_refusal_note(&found, &self.txn.options))
                            };
                            return Err(failure(match (offset, note) {
                                (None, None) => SourceInferenceError::UnknownConstant(found),
                                (offset, note) => SourceInferenceError::UnknownConstantAt {
                                    name: found,
                                    offset,
                                    note,
                                },
                            }));
                        }
                        let spent = self.txn.budget.heartbeats_consumed;
                        // The failed attempt's locals disappear, but Lean's
                        // nextMacroScope, like spent heartbeats, survives.
                        if let (Some(saved), Some(active)) =
                            (&mut state.header_hygiene, &self.header_hygiene)
                        {
                            saved.next = active.next;
                        }
                        *self = state;
                        self.txn.budget.heartbeats_consumed = spent;
                        self.tick()?;
                        let sort = self.type_expected()?;
                        let type_ = self.hole(sort)?;
                        let id = FVarId(self.fresh_name()?);
                        self.txn
                            .lctx
                            .add_param(id.clone(), found, type_, BinderInfo::Implicit);
                        autos.push(self.txn.lctx.find(&id).expect("auto-bound local").clone());
                        state = self.clone();
                    }
                    Err(other) => {
                        if let Some(deferred) = self.header_deferred_error.take() {
                            return Err(deferred);
                        }
                        return Err(other);
                    }
                    Ok(value) => return Ok((autos, value)),
                }
            }
        })();
        self.in_auto_bound_header = saved_in_header;
        self.auto_bound_own_names = saved_own_names;
        self.header_deferred_error = saved_deferred_error;
        self.header_deferred_holes = saved_deferred_holes;
        self.postponed_binder_types = saved_postponed;
        result
    }

    /// `addAutoBoundImplicits` (Lean/Elab/Term/TermElabM.lean:2044-2058): an auto-bound implicit
    /// precedes the written binders, so its type may not mention one.
    pub(super) fn refuse_auto_bound_dependencies(
        &mut self,
        autos: &[LocalDecl],
        written: &[LocalDecl],
    ) -> Result<(), NatDefinitionElabError> {
        for auto in autos {
            let type_ = self.instantiate(&auto.type_)?;
            for binder in written {
                self.tick()?;
                let abstracted = type_
                    .abstract_fvar(&binder.id, 0)
                    .map_err(|_| failure(SourceInferenceError::Scope))?;
                if abstracted.has_loose_bvar(0) {
                    return Err(failure(SourceInferenceError::AutoBoundDependsOnExplicit {
                        auto: auto.user_name.clone(),
                        explicit: binder.user_name.clone(),
                    }));
                }
            }
        }
        Ok(())
    }

    /// The rest of `addAutoBoundImplicits` with `mkForallFVars'` (vendored
    /// `Lean/Elab/Term/TermElabM.lean:1964-2058`, `Lean/Meta/ForEachExpr.lean:84-142`): a hole
    /// the elaborated header leaves in an auto-bound implicit's type becomes one more implicit
    /// binder, just before the first auto whose type mentions it. `(h : (a :: [b]).length = 3)`
    /// leaves `a b : ?α` and binds `{α✝ : Type u_1} {a b : α✝}`. The binder is named after the
    /// parameter the hole first fills (`List.length`'s `α`), or `x` when it fills none.
    /// `parameters` starts with the `autos` auto-bound locals; the new locals join them there
    /// and in the local context.
    pub(super) fn generalize_auto_bound_holes(
        &mut self,
        parameters: &mut Vec<LocalDecl>,
        autos: usize,
        expected: &Expr,
    ) -> Result<(), NatDefinitionElabError> {
        // `collectUnassignedMVars` over each auto's type in turn: the holes it adds go before it.
        let mut holes: Vec<MVarId> = Vec::new();
        let mut before: Vec<usize> = Vec::new();
        for (position, auto) in parameters[..autos].iter().enumerate() {
            let type_ = self.instantiate(&auto.type_)?;
            self.collect_unassigned_holes(&type_, &mut holes)?;
            before.resize(holes.len(), position);
        }
        if holes.is_empty() {
            return Ok(());
        }
        // `setMVarUserNamesAt` over the binder types, holes and autos first, then the type.
        let mut terms = Vec::with_capacity(holes.len() + parameters.len() + 1);
        for hole in &holes {
            let decl = self.txn.mvars.get_decl(hole).cloned();
            let decl = decl.ok_or_else(|| failure(SourceInferenceError::Scope))?;
            terms.push(self.instantiate(&decl.type_)?);
        }
        for parameter in parameters.iter() {
            let type_ = parameter.type_.clone();
            terms.push(self.instantiate(&type_)?);
        }
        terms.push(self.instantiate(expected)?);
        let mut stems: std::collections::HashMap<MVarId, Name> = std::collections::HashMap::new();
        for term in &terms {
            self.name_holes_by_parameter(term, &holes, &mut stems)?;
        }
        let mut locals = Vec::with_capacity(holes.len());
        for hole in &holes {
            let stem = stems
                .get(hole)
                .cloned()
                .unwrap_or_else(|| Name::from_components(["x"]));
            let user_name = self.fresh_inaccessible(&stem)?;
            let decl = self.txn.mvars.get_decl(hole).cloned();
            let decl = decl.ok_or_else(|| failure(SourceInferenceError::Scope))?;
            let type_ = self.instantiate(&decl.type_)?;
            let id = FVarId(self.fresh_name()?);
            self.txn
                .assign_mvar(
                    hole.clone(),
                    Expr::fvar(id.clone()),
                    crate::mvar::AssignmentJustification::DirectDefEq,
                )
                .map_err(|error| {
                    failure(SourceInferenceError::Unification(Box::new(
                        UnificationError::Metavariable(error),
                    )))
                })?;
            locals.push((id, user_name, type_));
        }
        // Rebuild the local context with each new local just before its auto.
        let autos_ids: Vec<FVarId> = parameters[..autos]
            .iter()
            .map(|auto| auto.id.clone())
            .collect();
        let old = std::mem::take(&mut self.txn.lctx);
        for decl in old.decls() {
            self.tick()?;
            if let Some(position) = autos_ids.iter().position(|id| id == &decl.id) {
                for ((id, user_name, type_), _) in locals
                    .iter()
                    .zip(&before)
                    .filter(|(_, auto)| **auto == position)
                {
                    self.txn.lctx.add_param(
                        id.clone(),
                        user_name.clone(),
                        type_.clone(),
                        BinderInfo::Implicit,
                    );
                }
            }
            match &decl.value {
                Some(value) => {
                    self.txn.lctx.add_let(
                        decl.id.clone(),
                        decl.user_name.clone(),
                        decl.type_.clone(),
                        value.clone(),
                    );
                }
                None => {
                    self.txn.lctx.add_param(
                        decl.id.clone(),
                        decl.user_name.clone(),
                        decl.type_.clone(),
                        decl.binder_info,
                    );
                }
            }
        }
        // Written binder holes were created before these carriers existed.
        // Rebase only snapshots containing the corresponding auto: copying
        // the whole current context would grant access to later binders.
        for _ in 0..self.txn.mvars.len() {
            self.tick()?;
        }
        let mut saved: Vec<_> = self.txn.mvars.decls().keys().cloned().collect();
        saved.sort_by(|left, right| left.0.cmp(&right.0));
        for ((id, _, _), position) in locals.iter().zip(&before) {
            let local = self.txn.lctx.find(id).expect("generalized local").clone();
            let anchor = &autos_ids[*position];
            for hole in &saved {
                self.tick()?;
                let length = self
                    .txn
                    .mvars
                    .get_decl(hole)
                    .expect("saved metavariable")
                    .lctx
                    .len();
                for _ in 0..length {
                    self.tick()?;
                }
                self.txn
                    .mvars
                    .insert_local_before(hole, anchor, &local)
                    .map_err(|error| {
                        failure(SourceInferenceError::Unification(Box::new(
                            UnificationError::Metavariable(error),
                        )))
                    })?;
            }
        }
        let mut rebuilt = Vec::with_capacity(parameters.len() + locals.len());
        for (position, parameter) in parameters.iter().enumerate() {
            if position < autos {
                for ((id, _, _), _) in locals
                    .iter()
                    .zip(&before)
                    .filter(|(_, auto)| **auto == position)
                {
                    rebuilt.push(self.txn.lctx.find(id).expect("generalized local").clone());
                }
            }
            let decl = self.txn.lctx.find(&parameter.id);
            rebuilt.push(decl.expect("header parameter").clone());
        }
        *parameters = rebuilt;
        Ok(())
    }

    /// The pin's `collectUnassignedMVars` (vendored `Lean/Elab/Term/TermElabM.lean:1964-1987`):
    /// the unassigned holes of `type_` not yet in `found`, each after the holes of its own type,
    /// in `getMVars` order (a function before its argument, a domain before its body).
    fn collect_unassigned_holes(
        &mut self,
        type_: &Expr,
        found: &mut Vec<MVarId>,
    ) -> Result<(), NatDefinitionElabError> {
        let mut visited = found.clone();
        let mut todo: std::collections::VecDeque<MVarId> = ordered_holes(type_).into();
        while let Some(hole) = todo.pop_front() {
            self.tick()?;
            visited.push(hole.clone());
            if self.txn.mvars.is_assigned(&hole) || found.contains(&hole) {
                continue;
            }
            let decl = self.txn.mvars.get_decl(&hole).cloned();
            let decl = decl.ok_or_else(|| failure(SourceInferenceError::Scope))?;
            let hole_type = self.instantiate(&decl.type_)?;
            let fresh: Vec<MVarId> = ordered_holes(&hole_type)
                .into_iter()
                .filter(|inner| !visited.contains(inner))
                .collect();
            if fresh.is_empty() {
                found.push(hole);
            } else {
                todo.push_front(hole);
                for inner in fresh.into_iter().rev() {
                    todo.push_front(inner);
                }
            }
        }
        Ok(())
    }

    /// The pin's `setMVarUserNamesAt` (vendored `Lean/Meta/ForEachExpr.lean:94-110`): each of
    /// `holes` without a stem yet, found as an argument of an application in `term`, takes the
    /// name of the parameter it fills. Applications are met outermost first, then the head,
    /// then the arguments, left to right.
    fn name_holes_by_parameter(
        &mut self,
        term: &Expr,
        holes: &[MVarId],
        stems: &mut std::collections::HashMap<MVarId, Name>,
    ) -> Result<(), NatDefinitionElabError> {
        let mut stack = vec![term.clone()];
        while let Some(expr) = stack.pop() {
            self.tick()?;
            if !expr.has_expr_mvar() {
                continue;
            }
            match expr.node() {
                ExprNode::App { .. } => {
                    let mut head = &expr;
                    let mut arguments = Vec::new();
                    while let ExprNode::App { f, a } = head.node() {
                        arguments.push(a.clone());
                        head = f;
                    }
                    arguments.reverse();
                    for (index, argument) in arguments.iter().enumerate() {
                        if let ExprNode::MVar { id } = argument.node()
                            && holes.contains(id)
                            && !stems.contains_key(id)
                            && let Some(name) = self.parameter_name(head, index)?
                        {
                            stems.insert(id.clone(), name);
                        }
                    }
                    for argument in arguments.into_iter().rev() {
                        stack.push(argument);
                    }
                    stack.push(head.clone());
                }
                ExprNode::Lam {
                    binder_type, body, ..
                }
                | ExprNode::ForallE {
                    binder_type, body, ..
                } => {
                    stack.push(body.clone());
                    stack.push(binder_type.clone());
                }
                ExprNode::LetE {
                    type_, value, body, ..
                } => {
                    stack.push(body.clone());
                    stack.push(value.clone());
                    stack.push(type_.clone());
                }
                ExprNode::MData { expr, .. } | ExprNode::Proj { expr, .. } => {
                    stack.push(expr.clone());
                }
                _ => {}
            }
        }
        Ok(())
    }

    /// The name of `head`'s `index`th parameter, read off its type's binders.
    fn parameter_name(
        &mut self,
        head: &Expr,
        index: usize,
    ) -> Result<Option<Name>, NatDefinitionElabError> {
        let mut type_ = match head.node() {
            ExprNode::Const { name, .. } => match self.txn.env.find(name) {
                Some(info) => info.constant_val().type_.clone(),
                None => return Ok(None),
            },
            ExprNode::FVar { id } => match self.txn.lctx.find(id) {
                Some(decl) => decl.type_.clone(),
                None => return Ok(None),
            },
            _ => return Ok(None),
        };
        for _ in 0..index {
            self.tick()?;
            let ExprNode::ForallE { body, .. } = type_.node() else {
                return Ok(None);
            };
            type_ = body.clone();
        }
        Ok(match type_.node() {
            ExprNode::ForallE { binder_name, .. } => Some(binder_name.clone()),
            _ => None,
        })
    }
}

/// The holes of `expr` in the pin's `getMVars` order (vendored `Lean/Util/CollectMVars.lean`):
/// a function before its argument, a domain before its body, each hole once.
fn ordered_holes(expr: &Expr) -> Vec<MVarId> {
    let mut holes = Vec::new();
    let mut stack = vec![expr.clone()];
    while let Some(expr) = stack.pop() {
        if !expr.has_expr_mvar() {
            continue;
        }
        match expr.node() {
            ExprNode::MVar { id } => {
                if !holes.contains(id) {
                    holes.push(id.clone());
                }
            }
            ExprNode::App { f, a } => {
                stack.push(a.clone());
                stack.push(f.clone());
            }
            ExprNode::Lam {
                binder_type, body, ..
            }
            | ExprNode::ForallE {
                binder_type, body, ..
            } => {
                stack.push(body.clone());
                stack.push(binder_type.clone());
            }
            ExprNode::LetE {
                type_, value, body, ..
            } => {
                stack.push(body.clone());
                stack.push(value.clone());
                stack.push(type_.clone());
            }
            ExprNode::MData { expr, .. } | ExprNode::Proj { expr, .. } => {
                stack.push(expr.clone());
            }
            _ => {}
        }
    }
    holes
}

/// A declaration's own short name, which its header never auto-binds (MutualDef.lean:213).
pub(super) fn own_short_name(name: &Name) -> Vec<Name> {
    match name.leaf_view() {
        LeafView::Str(spelled) => vec![Name::from_components([spelled])],
        _ => Vec::new(),
    }
}

fn definition_in_context(
    syntax: &Syntax,
    context: &mut Context,
) -> Result<Declaration, NatDefinitionElabError> {
    definition_in_context_named(syntax, context, None, None)
}

/// [`definition_elaboration`], with the pin's deprecation context: a declaration that is itself
/// `@[deprecated]` reports no deprecated constant in its header or body
/// (`withDeprecationContextFromAttrs`). The uses of a completed elaboration are published.
fn definition_in_context_named(
    syntax: &Syntax,
    context: &mut Context,
    generated_name: Option<Name>,
    recovered: Option<BodyRecovery<'_>>,
) -> Result<Declaration, NatDefinitionElabError> {
    if deprecated::deprecated_registration(syntax)?.is_some() {
        context.check_deprecated = false;
    }
    let declaration = definition_elaboration(syntax, context, generated_name, recovered);
    context.equation_pattern_source = None;
    // A successful structural member hands its owned patterns and recorded
    // macro rows to the group immediately after this call. The borrowed
    // syntax identity above must never cross that boundary.
    if declaration.is_err() || context.mutual_structural_member.is_none() {
        context.equation_patterns = None;
        context.clear_equation_macros();
    }
    let work = context.charge_equation_macro_work();
    context.equation_macro_work = None;
    let declaration = declaration
        .and_then(|declaration| work.map(|()| declaration))
        .map_err(|problem| context.named_stop(problem))?;
    context.publish_deprecated_uses()?;
    context.flush_simp_arg_lints();
    Ok(declaration)
}

fn definition_elaboration(
    syntax: &Syntax,
    context: &mut Context,
    generated_name: Option<Name>,
    recovered: Option<BodyRecovery<'_>>,
) -> Result<Declaration, NatDefinitionElabError> {
    context.check_preresolved_syntax(syntax)?;
    let expanded = context.expand_match_alternatives(syntax)?;
    let syntax = expanded.as_ref();
    let declaration = expect_node(
        syntax,
        &parser_kind(&["Command", "declaration"]),
        2,
        "declaration",
    )?;
    let modifiers = expect_node(
        &declaration[0],
        &parser_kind(&["Command", "declModifiers"]),
        7,
        "declaration modifiers",
    )?;
    scope::simp::registration(syntax)?;
    let mut is_protected = false;
    let mut is_noncomputable = false;
    let mut is_unsafe = false;
    for (index, modifier) in modifiers.iter().enumerate() {
        match index {
            0 => doc_comment_slot(modifier)?,
            1 => {}
            2 => {
                scope::visibility::modifier(modifier)?;
            }
            PROTECTED_SLOT => is_protected = protected_slot(modifier)?,
            // Validated, with the declaration kind, by `noncomputable_registration` below.
            NONCOMPUTABLE_SLOT => match compute_modifier_slot(modifier)? {
                ComputeModifier::Normal => is_noncomputable = false,
                ComputeModifier::Noncomputable => is_noncomputable = true,
                // A phase of compilation, not of elaboration: see `meta_slot`.
                ComputeModifier::Meta => is_noncomputable = false,
            },
            5 => match expect_null_args(modifier, "unsafe modifier")? {
                [] => {}
                [modifier] => {
                    let [keyword] = expect_node(
                        modifier,
                        &parser_kind(&["Command", "unsafe"]),
                        1,
                        "unsafe modifier",
                    )?
                    else {
                        return Err(failure(SourceInferenceError::Scope));
                    };
                    expect_atom(keyword, "unsafe", "unsafe modifier")?;
                    is_unsafe = true;
                }
                _ => return Err(failure(SourceInferenceError::Scope)),
            },
            6 if context
                .partial
                .as_ref()
                .is_some_and(|state| state.kind == partial::Kind::Partial) =>
            {
                partial::validate_modifier(modifier)?
            }
            _ => expect_empty_null(modifier, "empty declaration modifier")?,
        }
    }
    noncomputable_registration(syntax)?;
    context.declaration_is_noncomputable = is_noncomputable;
    context.txn.allow_unsafe = is_unsafe;
    if is_protected && generated_name.is_some() {
        return Err(NatDefinitionElabError::UnexpectedSyntax {
            expected: "a named protected declaration",
        });
    }
    let is_instance = matches!(&declaration[1], Syntax::Node { kind,.. } if kind==&parser_kind(&["Command","instance"]));
    let is_theorem = matches!(&declaration[1], Syntax::Node { kind,.. } if kind==&parser_kind(&["Command","theorem"]));
    let is_abbrev = matches!(&declaration[1], Syntax::Node { kind,.. } if kind==&parser_kind(&["Command","abbrev"]));
    // `opaque` is an opaque constant whose signature is a `declSig` and whose value is
    // optional (vendored `Lean/Elab/Declaration.lean`, `elabOpaque` via `mkDefViewOfOpaque`).
    let is_opaque = matches!(&declaration[1], Syntax::Node { kind,.. } if kind==&parser_kind(&["Command","opaque"]));
    // `axiom` is `"axiom " declId declSig` (vendored `Lean/Elab/Declaration.lean`,
    // `elabAxiom`): a theorem's header and no value.
    let is_axiom = matches!(&declaration[1], Syntax::Node { kind,.. } if kind==&parser_kind(&["Command","axiom"]));
    if is_unsafe {
        // MutualDef.check at the pin forbids unsafe theorems and unsafe
        // partial declarations. An axiom uses only its header below; it must
        // not acquire the recursive-definition state used by unsafe bodies.
        if is_theorem
            || context
                .partial
                .as_ref()
                .is_some_and(|state| state.kind != partial::Kind::Unsafe)
        {
            return Err(NatDefinitionElabError::UnexpectedSyntax {
                expected: "unsafe axiom, def, abbrev, opaque, or data instance without partial",
            });
        }
        if !is_axiom {
            context.partial.get_or_insert(partial::State {
                kind: partial::Kind::Unsafe,
                ..partial::State::default()
            });
        }
    }
    if is_opaque {
        let parts = expect_node(
            &declaration[1],
            &parser_kind(&["Command", "opaque"]),
            4,
            "opaque",
        )?;
        if expect_null_args(&parts[3], "opaque value")?.is_empty() {
            return opaque_without_value(declaration, parts, context, generated_name, is_unsafe);
        }
    }
    let instance_parts;
    let opaque_parts;
    let definition = if is_instance {
        let parts = instance_command::parts(&declaration[1])?;
        instance_parts = [
            parts.keyword.clone(),
            match parts.id {
                Some(id) => id.clone(),
                // Anonymous: a placeholder `declId` whose name is generated below,
                // once the signature is elaborated (`mkInstanceName`).
                None => Syntax::node(
                    parser_kind(&["Command", "declId"]),
                    vec![
                        Syntax::Ident {
                            info: fln_syntax::source::SourceInfo::None,
                            raw_val: fln_syntax::source::ByteSpan::default().into(),
                            val: Name::anonymous(),
                            preresolved: Vec::new(),
                        },
                        Syntax::node(Name::from_components(["null"]), Vec::new()),
                    ],
                ),
            },
            parts.signature.clone(),
            parts.value.clone(),
        ];
        &instance_parts[..]
    } else if is_opaque {
        let parts = expect_node(
            &declaration[1],
            &parser_kind(&["Command", "opaque"]),
            4,
            "opaque",
        )?;
        expect_atom(&parts[0], "opaque", "opaque keyword")?;
        let [value] = expect_null_args(&parts[3], "opaque value")? else {
            return Err(NatDefinitionElabError::UnexpectedSyntax {
                expected: "one opaque value",
            });
        };
        opaque_parts = [
            parts[0].clone(),
            parts[1].clone(),
            parts[2].clone(),
            value.clone(),
        ];
        &opaque_parts[..]
    } else {
        // An abbreviation has the definition's optional signature and value,
        // but no deriving slot (Lean.Parser.Command.abbrev at the pin); an axiom
        // has a theorem's `declId declSig` and no value at all.
        let (kind, keyword, arity) = if is_theorem {
            ("theorem", "theorem", 4)
        } else if is_axiom {
            ("axiom", "axiom", 3)
        } else if is_abbrev {
            ("abbrev", "abbrev", 4)
        } else {
            ("definition", "def", 5)
        };
        let parts = expect_node(
            &declaration[1],
            &parser_kind(&["Command", kind]),
            arity,
            "named declaration",
        )?;
        expect_atom(&parts[0], keyword, "declaration keyword")?;
        parts
    };
    let id = expect_node(
        &definition[1],
        &parser_kind(&["Command", "declId"]),
        2,
        "declaration id",
    )?;
    let Syntax::Ident { val: name, .. } = &id[0] else {
        return Err(NatDefinitionElabError::AnonymousDeclarationName);
    };
    let anonymous_instance = is_instance && name.is_anonymous() && generated_name.is_none();
    // An `example` arrives here as a `def` under its generated name (`example_in_context`).
    let is_example = generated_name.is_some();
    if name.is_anonymous() && !anonymous_instance {
        return Err(NatDefinitionElabError::AnonymousDeclarationName);
    }
    if is_protected {
        context.check_protected_declaration_name(name)?;
    }
    // Anonymous examples retain their surrounding lookup scope. Their internal
    // numeric identity is never a source namespace or a recursive source name.
    // An anonymous instance stays in the current namespace; its name is generated
    // after its signature.
    let mut owned_name = match generated_name {
        Some(generated) => generated,
        None if anonymous_instance => Name::anonymous(),
        None => {
            let owned = context.enter_declaration(name)?;
            if !is_axiom {
                context.ensure_equation_names_available(&owned)?;
            }
            owned
        }
    };
    context.local_function_lifting.parent =
        (!owned_name.is_anonymous()).then(|| owned_name.clone());
    context.diagnostic_declaration = (!owned_name.is_anonymous()).then(|| owned_name.clone());
    // The pin tags a protected declaration before elaborating its body, and
    // names its recursive local `<last namespace component>.<short name>`, so
    // the body cannot reach it by its atomic name either.
    context.protected_declarations = is_protected
        .then(|| owned_name.clone())
        .into_iter()
        .collect();
    context.declare_levels(&id[1])?;
    context.infer_level_params = true;
    let signature = expect_node(
        &definition[2],
        &parser_kind(&[
            "Command",
            if is_theorem || is_instance || is_opaque || is_axiom {
                "declSig"
            } else {
                "optDeclSig"
            },
        ]),
        2,
        "declaration signature",
    )?;
    // The pin's `withAutoBoundImplicit` (Lean/Elab/Term/TermElabM.lean:1932-1955): an unknown
    // atomic name in the header restores the header's state, becomes an implicit local of a
    // fresh type, and the header is elaborated again. Never the definition's own name
    // (MutualDef.lean:213). See `auto_bound_name` for which names.
    let mut own_names = own_short_name(name);
    if let Some(group) = context
        .partial
        .as_ref()
        .and_then(|state| state.group.as_ref())
    {
        for name in &group.names {
            own_names.extend(own_short_name(name));
        }
    }
    if (is_instance || (is_opaque && context.mutual_member.is_none()))
        && context
            .partial
            .as_ref()
            .is_none_or(|state| state.group.is_none())
    {
        context.begin_header_hygiene();
    }
    let (autos, (mut parameters, mut expected)) =
        context.with_auto_bound_implicits(&own_names, |context| {
            let parameters = context.bind_parameters(&signature[0])?;
            let expected = if is_theorem || is_instance || is_opaque || is_axiom {
                let parts = expect_node(
                    &signature[1],
                    &parser_kind(&["Term", "typeSpec"]),
                    2,
                    "theorem type",
                )?;
                expect_atom(&parts[0], ":", "theorem type colon")?;
                Some(context.type_term(&parts[1])?)
            } else {
                optional_type_syntax(&signature[1])?
                    .map(|syntax| context.type_term(syntax))
                    .transpose()?
            };
            Ok((parameters, expected))
        })?;
    context.refuse_auto_bound_dependencies(&autos, &parameters)?;
    let auto_count = autos.len();
    parameters.splice(0..0, autos);
    context.infer_level_params = false;
    // Later binders may determine earlier class inputs, but the body may not
    // rescue a stuck header instance. An explicit result also closes ordinary
    // header holes; inferred results may still constrain ordinary parameters.
    context.resolve_instances(true)?;
    context.resume_postponed_eliminators(true)?;
    if let Some(expected) = &expected {
        context.flush(true)?;
        context.generalize_auto_bound_holes(&mut parameters, auto_count, expected)?;
        let mut types = Vec::with_capacity(parameters.len() + 1);
        for parameter in &parameters {
            types.push(context.instantiate(&parameter.type_)?);
        }
        types.push(context.instantiate(expected)?);
        // Universe holes may still be constrained by the body. Ordinary term
        // holes and unresolved header instances must not cross this boundary.
        context.require_resolved_terms(&types)?;
    } else if auto_count > 0 {
        context.flush(true)?;
        // `MutualDef.elabHeaders` (`Lean/Elab/MutualDef.lean:266-278`) creates the
        // omitted result hole before `addAutoBoundImplicits` and `mkForallFVars'`.
        // Any unassigned expression carrier hole `?h` in an auto-bound parameter's
        // type stays unabstracted in the reverted result hole's metavariable type
        // (`MetavarContext.lean:1204,1242`), whose scope precedes the generalized
        // `α✝` binder introduced by `forallBoundedTelescope`, so body unification
        // always rejects it while resolved/sort-only auto types proceed.
        let mut holes = Vec::new();
        for auto in &parameters[..auto_count] {
            let type_ = context.instantiate(&auto.type_)?;
            context.collect_unassigned_holes(&type_, &mut holes)?;
        }
        if !holes.is_empty() {
            if let Some(error) = context.postponed_application_errors.first() {
                return Err(error.clone());
            }
            return Err(failure(SourceInferenceError::UnresolvedHoles {
                count: holes.len(),
            }));
        }
    }
    let (proof_instance, hidden_instance) = if is_instance {
        let result = expected
            .as_ref()
            .ok_or_else(|| failure(SourceInferenceError::ExpectedType))?;
        context.validate_instance_binder(result)?;
        instance_command::prepare_header(context, &parameters, result, &modifiers[1])?
    } else {
        (false, false)
    };
    if anonymous_instance {
        let expected = expected
            .as_ref()
            .ok_or_else(|| failure(SourceInferenceError::ExpectedType))?;
        owned_name = context.generated_instance_name(&parameters, expected)?;
        context.local_function_lifting.parent = Some(owned_name.clone());
        context.diagnostic_declaration = Some(owned_name.clone());
    }
    if is_instance {
        context.finish_header_hygiene(&owned_name, &mut parameters, true)?;
    }
    if is_instance && let Some(target) = expected.as_mut() {
        // Mirror pinned `MutualDef.elabHeaders` (line 272-273): `cleanupOfNat` runs
        // on the elaborated instance type AFTER anonymous instance naming so
        // `OfNat Bit 0` generates `instOfNatBitOfNatNat` while the admitted type
        // carries the cleaned `OfNat Bit 0` literal (issue #1389).
        *target = instance_command::cleanup_of_nat(context, target)?;
    }
    if is_instance && !hidden_instance {
        // Naming may consult the private predecessor only for collisions. Once
        // the name is chosen, an exposed body retains only its public world.
        context.private_proof_body = None;
    }
    if let Some(probe) = &mut context.declaration_header_probe {
        *probe = if is_instance {
            hidden_instance
        } else {
            context.source_scope.exports_declaration() && !context.source_scope.expose_definitions
        };
        return Err(failure(SourceInferenceError::ObservationComplete));
    }
    let name = &owned_name;
    if context.aux_names.is_none() {
        // `withDeclName` (vendored Lean/Elab/Term/TermElabM.lean:679-683) names auxiliaries after
        // the declaration. A lone theorem's body is elaborated in a forked child generator when
        // `Elab.async` holds, the command line's default (`elabAsync`, Lean/Elab/MutualDef.lean:
        // 1237-1243; Lean/Elab/Frontend.lean:265-266).
        let child = is_theorem
            && context.partial.is_none()
            && context.mutual_member.is_none()
            && context
                .txn
                .options
                .get_bool(&Name::from_components(["Elab", "async"]), true);
        context.aux_names = Some(tactics::AuxNames::new(name.clone(), child));
    }
    if is_axiom
        || context
            .partial
            .as_ref()
            .and_then(|state| state.group.as_ref())
            .is_some_and(|group| group.header_only)
    {
        let expected = expected.ok_or_else(|| failure(SourceInferenceError::ExpectedType))?;
        return axiom_from_header(context, name, parameters, expected, is_axiom && is_unsafe);
    }
    let theorem_section_parameters = if is_theorem {
        let mut roots: Vec<_> = parameters.iter().map(|local| local.type_.clone()).collect();
        roots.extend(expected.iter().cloned());
        let selected = context.section_parameters(&roots, true)?;
        context.restrict_section_locals(&selected);
        Some(selected)
    } else {
        None
    };
    let prop_header = if is_theorem {
        true
    } else if !is_instance
        && let Some(result) = &expected
        && let Some(sort) = context.known_type(result)?
    {
        let sort = context.whnf(&sort)?;
        matches!(sort.node(), ExprNode::Sort { level } if level.normalize().is_zero())
    } else {
        false
    };
    if prop_header {
        // `levelMVarToParamHeaders` (`MutualDef.lean:1148-1161`): eagerly convert
        // universe metavariables occurring in theorem headers or `Prop`-typed
        // headers (including `example ... : Prop`) to universe parameters before
        // elaborating the body.
        let mut roots: Vec<_> = parameters.iter().map(|local| local.type_.clone()).collect();
        roots.extend(expected.iter().cloned());
        // An unused section variable may still have an inferred type. Only
        // the variables captured by this header participate in its universe
        // generalization; their holes must be solved by this declaration.
        let section = if let Some(selected) = &theorem_section_parameters {
            selected.clone()
        } else {
            context.section_parameters(&roots, false)?
        };
        roots.extend(section.iter().map(|local| local.type_.clone()));
        context.generalize_declaration_universes(&roots)?;
    }
    if prop_header || proof_instance {
        for parameter in &mut parameters {
            parameter.type_ = context.instantiate(&parameter.type_)?;
        }
        if let Some(expected) = &mut expected {
            *expected = context.instantiate(expected)?;
        }
        let locals = context.txn.lctx.decls().to_vec();
        let mut lctx = LocalContext::new();
        for mut local in locals {
            local.type_ = context.instantiate(&local.type_)?;
            if let Some(value) = &mut local.value {
                *value = context.instantiate(value)?;
            }
            tactics::eliminate::add_local(&mut lctx, &local);
        }
        context.txn.lctx = lctx;
    }
    if context.statement_probe.is_some() {
        let (Some(section), Some(expected)) = (&theorem_section_parameters, &expected) else {
            return Err(failure(SourceInferenceError::Scope));
        };
        let mut statement = context.closed_theorem_header(name, &parameters, section, expected)?;
        // A public theorem keeps the type as its header has it: see `enter_public_theorem_proof`.
        if context.private_proof_body.is_none() {
            statement.type_ = context.published_type(statement.type_, &statement.level_params)?;
        }
        context.statement_probe = Some(Some(statement));
        return Err(failure(SourceInferenceError::ObservationComplete));
    }
    if proof_instance && context.source_scope.exports_declaration() {
        context.public_instance_signature = Some(instance_command::PublicHeader::freeze(
            context,
            name,
            &parameters,
            expected
                .as_ref()
                .ok_or_else(|| failure(SourceInferenceError::ExpectedType))?,
        )?);
        if hidden_instance {
            context.enter_private_proof()?;
            context.private_instance_body = true;
        }
    } else if hidden_instance && context.source_scope.exports_declaration() {
        context.enter_public_definition_body(&parameters, expected.as_ref())?;
        context.private_instance_body = true;
    } else if context.private_definition_body {
        context.enter_public_definition_body(&parameters, expected.as_ref())?;
    } else if context.private_proof_body.is_some() {
        context.enter_public_theorem_proof(
            name,
            &parameters,
            theorem_section_parameters
                .as_deref()
                .ok_or_else(|| failure(SourceInferenceError::Scope))?,
            expected
                .as_ref()
                .ok_or_else(|| failure(SourceInferenceError::ExpectedType))?,
        )?;
    }
    // ubs:ignore[rust.security.constant-time-compare] Public parser-node kinds carry no secret.
    let equations = definition[3].kind() == Some(&parser_kind(&["Command", "declValEqns"]));
    let struct_instance;
    let empty_suffix;
    // `whereStructInst` is any declaration's value (`declVal`, `Lean/Parser/Command.lean`).
    let (body, termination, where_clause) =
        // ubs:ignore[rust.security.constant-time-compare] Public parser-node kinds carry no secret.
        if definition[3].kind() == Some(&parser_kind(&["Command", "whereStructInst"])) {
            let where_clause;
            (struct_instance, where_clause) = where_struct_instance(&definition[3])?;
            empty_suffix = Syntax::node(
                parser_kind(&["Termination", "suffix"]),
                vec![
                    Syntax::node(Name::from_components(["null"]), Vec::new()),
                    Syntax::node(Name::from_components(["null"]), Vec::new()),
                ],
            );
            (&struct_instance, &empty_suffix, where_clause)
        } else if equations {
            let parts = expect_node(
                &definition[3],
                &parser_kind(&["Command", "declValEqns"]),
                1,
                "equation value",
            )?;
            let parts = expect_node(
                &parts[0],
                &parser_kind(&["Term", "matchAltsWhereDecls"]),
                3,
                "equation alternatives",
            )?;
            (&parts[0], &parts[1], &parts[2])
        } else {
            let parts = expect_node(
                &definition[3],
                &parser_kind(&["Command", "declValSimple"]),
                4,
                "definition value",
            )?;
            expect_atom(&parts[0], ":=", "definition assignment")?;
            (&parts[1], &parts[2], &parts[3])
        };
    // The pin marks every declaration but an `example` whose value is exactly `:= rfl`
    // `@[defeq]` (`elabMutualDef`, vendored `Lean/Elab/MutualDef.lean:1531`), and validating
    // that attribute is how it reports such a declaration's false statement.
    let rfl_value = !is_example
        && !equations
        && matches!(body, Syntax::Ident { val, .. } if *val == Name::from_components(["rfl"]))
        && matches!(termination, Syntax::Node { args, .. }
            if args.iter().all(|part| matches!(part, Syntax::Node { args, .. } if args.is_empty())))
        && matches!(where_clause, Syntax::Node { args, .. } if args.is_empty());
    let termination =
        recursion::termination_hint(termination, !is_instance && !is_abbrev && !is_opaque)?;
    // An ordinary mutual group judges its members' hints once its recursive
    // components are known (`partial::group::ordinary`).
    if context
        .partial
        .as_ref()
        .is_some_and(|state| !state.ordinary)
        && !matches!(
            termination,
            None | Some(recursion::TerminationHint::Automatic)
        )
    {
        return Err(NatDefinitionElabError::UnexpectedSyntax {
            expected: "no termination_by or decreasing_by on partial def",
        });
    }
    if !is_theorem && !is_instance && !is_abbrev && !is_opaque {
        expect_empty_null(&definition[4], "absent definition clauses")?;
    }
    let header_parameters = parameters.len();
    let generated;
    // The pin keeps an equation definition's type as its header wrote it (`declValEqns`): the
    // alternatives' pattern columns are the value's `fun`s, not binders of the type. So neither
    // their generated names nor a function type unfolded to open them reach the declaration.
    let mut written_type = None;
    let body = if equations {
        let declared_type = expected
            .as_ref()
            .ok_or_else(|| failure(SourceInferenceError::ExpectedType))?;
        written_type = Some(declared_type.clone());
        let (syntax, result_type) =
            context.equation_function(body, declared_type, &mut parameters)?;
        generated = syntax;
        expected = Some(result_type);
        &generated
    } else if let Some(syntax) = context.open_recursive_pattern_function(body, name)? {
        generated = syntax;
        &generated
    } else {
        body
    };
    // `where` declarations scope over the body as `let rec` declarations, the pin's
    // `expandWhereDecls`; each is its own group here, so a later one may call an
    // earlier one. An optional `finally` tactic discharges synthetic holes (`?_`/`?x`)
    // left open in the body (`Lean/Elab/WhereFinally.lean`, `MutualDef.lean:673-715`).
    let with_where;
    let mut where_finally: Option<Option<&Syntax>> = None;
    let body = match expect_null_args(where_clause, "where clause")? {
        [] => body,
        [where_decls] => {
            let (expanded, finally_tactic) = where_body(where_decls, body)?;
            with_where = expanded;
            where_finally = finally_tactic;
            &with_where
        }
        _ => return Err(failure(SourceInferenceError::Scope)),
    };
    context.watch_equation_patterns(body);
    let root_body = equation_theorems::capture::under_lambdas(body);
    context.root_def_match_syntax = (!is_theorem
        && !is_example
        && !is_opaque
        && !is_axiom
        && root_body.kind() == Some(&parser_kind(&["Term", "match"])))
    .then_some(std::ptr::from_ref(root_body).addr());
    context
        .header_parameters
        .extend(parameters.iter().map(|local| local.id.clone()));
    // The pin cleans the ambient section locals as well as the freshly opened
    // header domains when it enters the declaration's value (MutualDef.lean).
    if context.traces.enabled() {
        let locals = context.txn.lctx.decls().iter();
        (context.seldom.trace_body_binders).extend(locals.map(|local| local.id.clone()));
    }
    if let Some(recovery) = &mut context.guarded_instance {
        recovery.in_body = true;
    }
    let where_finally_depth = where_finally.is_some().then(|| context.begin_refinement());
    context.where_finally_refinement_depth = where_finally_depth;
    // The body shares the declaration's quotation scope supply with its
    // signature. Anonymous lambda names persist in the private .olean.
    if is_opaque && context.header_hygiene.is_some() {
        context.begin_opaque_body(name)?;
    }
    let body_result = context.definition_body(
        name,
        &parameters,
        body,
        expected.clone(),
        termination.as_ref(),
        header_parameters,
    );
    context.where_finally_refinement_depth = None;
    if is_opaque {
        context.header_hygiene = None;
    }
    let where_finally_frame = where_finally_depth
        .map(|depth| context.pop_refinement_frame(depth))
        .transpose()?;
    context.root_def_match_syntax = None;
    if let Some(recovery) = &mut context.guarded_instance {
        recovery.in_body = false;
    }
    // A refused `:= rfl` value whose statement the kernel refutes is refused for that reason,
    // the pin's `Not a definitional equality` (`validateDefEqAttr`). The query's own nonanswer
    // leaves the body's refusal as it was; resource stops and faults never reach it.
    let body_result = match body_result {
        Err(problem) if rfl_value && instances::nonmatch(&problem) => {
            Err(match context.rfl_value_refutation(expected.as_ref()) {
                Ok(Some(verdict)) => {
                    failure(SourceInferenceError::ConversionRefused(Box::new(verdict)))
                }
                Ok(None) | Err(_) => problem,
            })
        }
        result => result,
    };
    let mut term = match body_result {
        Err(problem) => {
            let Some(recovery) = recovered.filter(|recovery| {
                !is_example && expected.is_some() && (recovery.can_recover)(&problem)
            }) else {
                return Err(problem);
            };
            let expected = expected.as_ref().expect("checked above");
            // definition_body has restored the checked header state and
            // preserved the work spent by the failed body.
            let Ok(proof) = context.labeled_sorry(body, expected.clone(), true) else {
                return Err(problem);
            };
            *recovery.error = Some(problem);
            proof
        }
        Ok(term) => term,
    };
    // `shouldGenCodeFor` does not emit recursive executable companions for
    // explicitly noncomputable declarations or theorems (which are erased proofs).
    if is_noncomputable || is_theorem {
        context.well_founded_executable = None;
    }
    if is_theorem {
        context.well_founded_definition = false;
    }
    // The pin's `isValidMacroInline` (vendored `Lean/Compiler/InlineAttrs.lean:31`): a
    // recursive definition does not take `[macro_inline]`.
    if context.recursive_definition && scope::simp::macro_inline_requested(syntax)? {
        return Err(scope::simp::invalid_macro_inline(syntax));
    }
    if let Some(expected) = expected {
        term.type_ = expected;
    }
    let columns: std::collections::HashSet<_> = parameters[header_parameters..]
        .iter()
        .map(|local| local.id.clone())
        .collect();
    if let Some(written) = written_type {
        term.type_ = written;
    }
    // Section variables are fixed during recursion, not recursive arguments.
    // Only after body elaboration are their used dependencies prepended.
    if let (Some(finally_tactic), Some(frame)) = (where_finally, where_finally_frame) {
        context.resolve_instances_with_defaults()?;
        context.resume_postponed_eliminators(false)?;
        context.flush(false)?;
        let mut goals = Vec::new();
        for (hole_name, mut goal) in frame.holes {
            context.tick()?;
            if context.txn.mvars.is_assigned(&goal.id) {
                continue;
            }
            goal.target = context.instantiate(&goal.target)?;
            if let Some(tag) = hole_name {
                context.goal_tags.insert(goal.id.clone(), tag);
            }
            goals.push(goal);
        }
        if !goals.is_empty() {
            let Some(tactic) = finally_tactic else {
                return Err(failure(SourceInferenceError::Tactic(
                    tactics::TacticError::UnsolvedGoals { count: goals.len() },
                )));
            };
            let saved_lctx = context.txn.lctx.clone();
            let private_proofs = !context.private_auxiliary_declarations
                && context.private_decl_world.is_some()
                && context.allow_auxiliary_declarations
                && (context.aux_names.is_some() || context.diagnostic_declaration.is_some())
                && !context.backward_proofs_in_public()
                && {
                    let mut all_prop = true;
                    for goal in &goals {
                        context.txn.lctx = goal.lctx.clone();
                        let is_prop = match context.known_type(&goal.target)? {
                            Some(sort) => matches!(
                                context.whnf(&sort)?.node(),
                                ExprNode::Sort { level } if level.normalize().is_zero()
                            ),
                            None => false,
                        };
                        if !is_prop {
                            all_prop = false;
                            break;
                        }
                    }
                    all_prop
                };
            context.txn.lctx = saved_lctx.clone();
            if private_proofs {
                let state = context.enter_private_proof_tactic(None)?;
                let mut priv_goals = Vec::with_capacity(goals.len());
                let mut priv_ids = Vec::with_capacity(goals.len());
                for goal in &goals {
                    context.txn.lctx = goal.lctx.clone();
                    let hole = context.hole(goal.target.clone())?;
                    let ExprNode::MVar { id } = hole.node() else {
                        return Err(failure(SourceInferenceError::Scope));
                    };
                    if let Some(tag) = context.goal_tags.get(&goal.id).cloned() {
                        context.goal_tags.insert(id.clone(), tag);
                    }
                    priv_ids.push(id.clone());
                    priv_goals.push(tactics::ProofGoal {
                        id: id.clone(),
                        lctx: goal.lctx.clone(),
                        target: goal.target.clone(),
                        introduced: Vec::new(),
                        no_implicit_lambda: goal.no_implicit_lambda,
                    });
                }
                let proof = context.start_decreasing_proof(tactic, priv_goals)?;
                let run = context.run_decreasing_proof(tactic, proof);
                run?;
                let mut solved = Vec::with_capacity(goals.len());
                for (goal, priv_id) in goals.iter().zip(priv_ids) {
                    let value = context.instantiate(&Expr::mvar(priv_id))?;
                    let target = context.instantiate(&goal.target)?;
                    solved.push((
                        goal.lctx.clone(),
                        Typed {
                            value,
                            type_: target,
                        },
                    ));
                }
                let bridged = context.finish_private_proof_batch(state, solved)?;
                for (goal, term) in goals.into_iter().zip(bridged) {
                    context.txn.lctx = goal.lctx.clone();
                    context.close_proof_goal(goal, term.value)?;
                }
                context.txn.lctx = saved_lctx;
            } else {
                let proof = context.start_decreasing_proof(tactic, goals)?;
                let run = context.run_decreasing_proof(tactic, proof);
                context.txn.lctx = saved_lctx;
                run?;
            }
        }
    }
    context.resolve_instances(true)?;
    context.resume_postponed_eliminators(true)?;
    context.flush(true)?;
    context.complete_local_functions()?;
    context.complete_partial_local_functions(&mut term, &parameters)?;
    context.close_partial_group_references(&mut term)?;
    let section_parameters = if let Some(selected) = theorem_section_parameters {
        selected
    } else {
        let mut roots: Vec<_> = parameters.iter().map(|local| local.type_.clone()).collect();
        roots.extend([term.type_.clone(), term.value.clone()]);
        if let Some(executable) = &context.well_founded_executable {
            roots.extend([
                executable.factory.type_.clone(),
                executable.factory.value.clone(),
            ]);
        }
        context.section_parameters(&roots, false)?
    };
    let public_definition_type = context
        .public_definition_header
        .clone()
        .map(|header| header.close(context, &section_parameters, &term.type_))
        .transpose()?;
    let partial_captures = section_parameters.clone();
    if let Some(executable) = &mut context.well_founded_executable {
        executable.captures = partial_captures.clone();
    }
    let instance_type = context
        .public_instance_signature
        .clone()
        .map(|header| header.close(context, name, &section_parameters))
        .transpose()?;
    parameters.splice(0..0, section_parameters);
    let mut universe_roots: Vec<_> = parameters
        .iter()
        .map(|parameter| parameter.type_.clone())
        .collect();
    let mut headers = universe_roots.clone();
    let mut bodies = Vec::new();
    let mut group = vec![[term.type_.clone(), term.value.clone()]];
    if let Some(executable) = &context.well_founded_executable {
        group.push([
            executable.factory.type_.clone(),
            executable.factory.value.clone(),
        ]);
    }
    group.extend(context.local_function_lifting.roots());
    group.extend(context.partial_local_roots());
    group.extend(context.well_founded_local_roots());
    for [type_, value] in group {
        headers.push(type_.clone());
        bodies.push(value.clone());
        universe_roots.extend([type_, value]);
    }
    context.generalize_header_universes(&headers, &bodies)?;
    context.publish_well_founded_locals(&universe_roots)?;
    context.close_partial_local_references(&mut term, &parameters, &partial_captures)?;
    let mut term = context.finish(term)?;
    term.value = context.beta_reduce_local_applications(&term.value)?;
    context.close_partial_reference(&mut term, &parameters, &partial_captures)?;
    // Preserve the source's actual lambda stages. Eta-expanding a computed
    // function moves its strict initializer under a new binder and delays it
    // until an argument arrives. Native runtime preparation owns function
    // aliases and computed closures without changing the admitted term.
    for local in parameters.into_iter().rev() {
        let LocalDecl {
            id,
            user_name: name,
            type_: domain,
            binder_info: style,
            ..
        } = local;
        let domain = context.instantiate(&domain)?;
        term.value = term
            .value
            .abstract_fvar(&id, 0)
            .map_err(|_| failure(SourceInferenceError::Scope))?;
        term.type_ = term
            .type_
            .abstract_fvar(&id, 0)
            .map_err(|_| failure(SourceInferenceError::Scope))?;
        term.value = Expr::lam(name.clone(), domain.clone(), term.value, style);
        // A pattern column binds only the value (`written_type` above).
        if !columns.contains(&id) {
            term.type_ = Expr::forall_e(name, domain, term.type_, style);
        }
    }
    let term = context.finish(term)?;
    if term.value.has_fvar()
        || term.type_.has_fvar()
        || term.value.has_loose_bvars()
        || term.type_.has_loose_bvars()
    {
        return Err(failure(SourceInferenceError::Scope));
    }
    // `shouldGenCodeFor` at the pin excludes theorems and noncomputable declarations.
    // These still pass ordinary term elaboration and council admission, but a missing
    // runtime recursor implementation is irrelevant when no code may be generated.
    if !is_theorem && !proof_instance && !is_noncomputable {
        if scope::executable::registrations(syntax)?
            .iter()
            .all(scope::executable::Attribute::is_tag)
            && !scope::simp::macro_inline(syntax)?
        {
            // Plain compiler/printer tags leave ordinary code eligibility intact.
            // A failed `main` check ends compilation before any other.
            let main_failed = context.check_main_type(name, &term.type_, syntax)?;
            // The pin compiles the recursive pre-definition, not the logical
            // `WellFounded.fix` term whose accessibility proof is erased.
            // Keep self as a typed local while checking dependencies; only
            // the separately admitted companion may contain recursive Consts.
            let executable = context
                .well_founded_executable
                .as_ref()
                .map(|body| body.factory.clone());
            let executable = executable.map(|body| context.finish(body)).transpose()?;
            context.noncomputable_definition = context.noncomputable_definition
                || main_failed
                || context.check_definition_codegen(executable.as_ref().unwrap_or(&term))?;
        } else {
            // The declared body remains fully typed and checked, but the pin
            // compiles the executable replacement instead of that logical body.
            // Effective `[macro_inline]` declarations generate no standalone
            // code; their unevaluated bodies are checked at compiled callers.
            context.validate_codegen_metadata()?;
        }
    }
    let type_ = if let Some(header) = public_definition_type {
        context.instantiate(&header)?
    } else {
        instance_type.unwrap_or(term.type_)
    };
    let level_params = match context
        .partial_local_levels()
        .or_else(|| context.local_function_lifting.levels.take())
    {
        Some(levels) => levels,
        None => context.declaration_levels(&[type_.clone(), term.value.clone()])?,
    };
    // `PreDefinition.letToHaveType`: later elaboration observes the published
    // type, including the opacity of lets whose bodies check without unfolding
    // their local values. Keep the final kernel admission as the authority.
    let type_ = context.published_type(type_, &level_params)?;
    let mut base = ConstantVal {
        name: name.clone(),
        level_params,
        type_,
    };
    if is_theorem || proof_instance {
        if let Some(signature) = &context.public_theorem_signature {
            // ubs:ignore[rust.security.constant-time-compare] These are public declaration names and universe parameters, not cryptographic signatures.
            if base.name != signature.name || base.level_params != signature.level_params {
                return Err(NatDefinitionElabError::UnexpectedSyntax {
                    expected: "a public theorem proof preserving its closed signature",
                });
            }
            // Equation elaboration may introduce fresh binder names or unfold
            // a function-valued statement while building its proof. Preserve
            // the exact original statement; ordinary theorem admission checks
            // the produced proof against this frozen header, not that rebuilt
            // body type. No proof can change the public declaration's type.
            base = signature.clone();
        }
        Ok(Declaration::Thm(fln_env::constants::TheoremVal {
            base,
            value: term.value,
            all: vec![name.clone()],
        }))
    } else if is_opaque
        && !context.partial.as_ref().is_some_and(|state| {
            state.kind == partial::Kind::Unsafe
                && (state.reference.is_some() || state.group.is_some())
        })
    {
        // `addPreDefinitions` sends a nonrecursive opaque to `addNonRecAux`,
        // preserving its unsafe flag. Its value still passes the opaque
        // declaration's ordinary safe checker. A surviving unsafe self-edge
        // or mutual unsafe group instead takes `addAndCompileUnsafe` below,
        // retaining the executable recursive body as an unsafe definition
        // with opaque hints.
        Ok(Declaration::Opaque(fln_env::constants::OpaqueVal {
            base,
            value: term.value,
            is_unsafe,
            all: vec![name.clone()],
        }))
    } else if context
        .partial
        .as_ref()
        .is_some_and(|state| state.kind == partial::Kind::Unsafe)
    {
        // Basic.addAndCompileUnsafe retains direct recursive references and
        // opaque hints. Even a nonrecursive unsafe definition stays Unsafe;
        // it never acquires a safe logical inhabitant or companion.
        let recursive = context
            .partial
            .as_ref()
            .is_some_and(|state| state.reference.is_some());
        let mut definition = DefinitionVal {
            base,
            hints: if recursive {
                ReducibilityHints::Opaque
            } else if is_abbrev {
                ReducibilityHints::Abbrev
            } else {
                context.regular_hints(&term.value)?
            },
            value: term.value,
            safety: DefinitionSafety::Unsafe,
            all: vec![name.clone()],
        };
        if scope::simp::macro_inline(syntax)? {
            definition.value = context
                .mark_source_recursors(&definition.value, &context.source_recursors.clone())?;
        }
        if context
            .partial
            .as_ref()
            .is_some_and(|state| state.group.is_some())
        {
            Ok(Declaration::Mutual(vec![definition]))
        } else {
            Ok(Declaration::Defn(definition))
        }
    } else if context
        .partial
        .as_ref()
        .is_some_and(|state| state.reference.is_some() || state.group.is_some())
    {
        base.name = Name::str(name.clone(), "_unsafe_rec");
        Ok(Declaration::Mutual(vec![DefinitionVal {
            all: vec![base.name.clone()],
            base,
            value: term.value,
            hints: ReducibilityHints::Opaque,
            safety: DefinitionSafety::Partial,
        }]))
    } else {
        let mut definition = DefinitionVal {
            base,
            hints: if is_abbrev {
                ReducibilityHints::Abbrev
            } else {
                context.regular_hints(&term.value)?
            },
            value: term.value,
            safety: DefinitionSafety::Safe,
            all: vec![name.clone()],
        };
        if let Some(captured) =
            context.capture_equation_info(&definition, body, partial_captures.len())?
        {
            context.equation_info = captured.record;
            // A definition with lifted local functions keeps its value: the lifting reads it.
            // So does an example: nobody declares a matcher that only its equations would need.
            if let Some(built) = captured.matcher
                && context.local_function_lifting.roots().next().is_none()
                && !context.inline_matcher_as_auxiliary
            {
                if !captured.recursive {
                    let state = context
                        .matcher_state
                        .get_or_insert_with(|| Box::new(MatcherState::default()));
                    state.compiled_value =
                        Some(std::mem::replace(&mut definition.value, built.value));
                    state.matchers.push(built.matcher);
                } else {
                    let mut sunfold_value = built.value;
                    if context.allow_auxiliary_declarations
                        && context.aux_names.as_ref().is_some_and(|aux| {
                            !aux.has_parents()
                                && *aux.prefix() != Name::from_components(["_example"])
                        })
                    {
                        let saved_lctx = std::mem::take(&mut context.txn.lctx);
                        let saved_levels = std::mem::replace(
                            &mut context.level_params,
                            definition.base.level_params.clone(),
                        );
                        let abstract_result = context.abstract_nested_proofs_in_context(
                            &mut sunfold_value,
                            &definition.base.type_,
                        );
                        context.txn.lctx = saved_lctx;
                        context.level_params = saved_levels;
                        abstract_result?;
                    }
                    let state = context
                        .matcher_state
                        .get_or_insert_with(|| Box::new(MatcherState::default()));
                    state.sunfold_matcher = Some((sunfold_value, built.matcher.info.clone()));
                    state.matchers.push(built.matcher);
                }
            }
        }
        if scope::simp::macro_inline(syntax)? {
            definition.value = context
                .mark_source_recursors(&definition.value, &context.source_recursors.clone())?;
        }
        context.tick()?;
        Ok(Declaration::Defn(definition))
    }
}

/// An axiom from its elaborated header (`elabAxiom`): the type, closed over its binders and
/// the section variables it uses (`mkForallFVars vars type (usedOnly := true)`), with its
/// universe parameters.
fn axiom_from_header(
    context: &mut Context,
    name: &Name,
    mut parameters: Vec<LocalDecl>,
    expected: Expr,
    is_unsafe: bool,
) -> Result<Declaration, NatDefinitionElabError> {
    context.resolve_instances(true)?;
    context.resume_postponed_eliminators(true)?;
    context.flush(true)?;
    let mut roots: Vec<_> = parameters.iter().map(|local| local.type_.clone()).collect();
    roots.push(expected.clone());
    let section = context.section_parameters(&roots, true)?;
    parameters.splice(0..0, section);
    let mut universe_roots: Vec<_> = parameters
        .iter()
        .map(|parameter| parameter.type_.clone())
        .collect();
    universe_roots.push(expected.clone());
    context.generalize_declaration_universes(&universe_roots)?;
    let mut type_ = context.instantiate(&expected)?;
    for local in parameters.into_iter().rev() {
        let LocalDecl {
            id,
            user_name,
            type_: domain,
            binder_info,
            ..
        } = local;
        let domain = context.instantiate(&domain)?;
        type_ = type_
            .abstract_fvar(&id, 0)
            .map_err(|_| failure(SourceInferenceError::Scope))?;
        type_ = Expr::forall_e(user_name, domain, type_, binder_info);
    }
    let type_ = context.instantiate(&type_)?;
    context.require_resolved(std::slice::from_ref(&type_))?;
    if type_.has_fvar() || type_.has_loose_bvars() {
        return Err(failure(SourceInferenceError::Scope));
    }
    let level_params = context.declaration_levels(std::slice::from_ref(&type_))?;
    Ok(Declaration::Axiom(fln_env::constants::AxiomVal {
        base: ConstantVal {
            name: name.clone(),
            level_params,
            type_,
        },
        is_unsafe,
    }))
}

/// The pin's `mkDefViewOfOpaque` (`Lean/Elab/DefView.lean:190–202`) inserts a
/// `default_or_ofNonempty%` term. Elaborate the header once, then synthesize the
/// logical witness in that binder context. Ordinary code eligibility and the
/// checked executable attributes still govern the completed opaque value.
fn opaque_without_value(
    declaration: &[Syntax],
    parts: &[Syntax],
    context: &mut Context,
    generated_name: Option<Name>,
    is_unsafe: bool,
) -> Result<Declaration, NatDefinitionElabError> {
    let value = |term: Syntax| {
        let null = || Syntax::node(Name::from_components(["null"]), Vec::new());
        let declaration_value = Syntax::node(
            parser_kind(&["Command", "declValSimple"]),
            vec![
                Syntax::atom(fln_syntax::source::SourceInfo::None, ":="),
                term,
                Syntax::node(
                    parser_kind(&["Termination", "suffix"]),
                    vec![null(), null()],
                ),
                null(),
            ],
        );
        let opaque = Syntax::node(
            parser_kind(&["Command", "opaque"]),
            vec![
                parts[0].clone(),
                parts[1].clone(),
                parts[2].clone(),
                Syntax::node(Name::from_components(["null"]), vec![declaration_value]),
            ],
        );
        Syntax::node(
            parser_kind(&["Command", "declaration"]),
            vec![declaration[0].clone(), opaque],
        )
    };
    let term = Syntax::node(
        parser_kind(&["Term", "defaultOrOfNonempty"]),
        vec![
            Syntax::atom(
                fln_syntax::source::SourceInfo::None,
                "default_or_ofNonempty%",
            ),
            Syntax::node(
                Name::from_components(["null"]),
                if is_unsafe {
                    vec![Syntax::atom(fln_syntax::source::SourceInfo::None, "unsafe")]
                } else {
                    Vec::new()
                },
            ),
        ],
    );
    definition_in_context_named(&value(term), context, generated_name, None)
}

pub(super) fn query(
    syntax: &Syntax,
    name: Name,
    environment: &Environment,
    kernel: Budget,
    evaluate: bool,
) -> Result<Declaration, NatDefinitionElabError> {
    query_in(
        syntax,
        name,
        &mut Context::new(environment, kernel),
        evaluate,
    )
    .map(|query| query.declaration)
}

/// [`query`] with names resolved in a source scope (namespaces, `open`). With the candidate
/// come the positions, in the scope's `variable` list, of the section variables it is closed
/// over, outermost first (see [`Context::close_query_section`]).
pub(super) fn query_scoped(
    syntax: &Syntax,
    name: Name,
    environment: &Environment,
    kernel: Budget,
    evaluate: bool,
    scope: &scope::SourceScope,
) -> Result<(Declaration, Vec<usize>), NatDefinitionElabError> {
    query_in(
        syntax,
        name,
        &mut Context::scoped(environment, kernel, scope)?,
        evaluate,
    )
    .map(|query| (query.declaration, query.section_variables))
}

/// The query candidate and the ordered declarations it needs in its scratch environment.
pub struct ElaboratedCheck {
    pub declaration: Declaration,
    pub section_variables: Vec<usize>,
    /// Query-only metavariables closed over after the section-variable binders.
    /// They are parameters of the checked candidate, not admitted assumptions.
    pub query_metavariables: usize,
    pub auxiliary_declarations: Vec<Declaration>,
}

struct QueryTerm {
    term: Typed,
    level_params: Vec<Name>,
    section_variables: Vec<usize>,
    query_metavariables: usize,
}

pub(super) fn check_with_auxiliaries(
    syntax: &Syntax,
    name: Name,
    environment: &Environment,
    kernel: Budget,
    scope: &scope::SourceScope,
) -> Result<ElaboratedCheck, NatDefinitionElabError> {
    let mut context = Context::scoped(environment, kernel, scope)?;
    if syntax.kind() == Some(&parser_kind(&["Command", "check"])) {
        // The reference runs `#check` under `withDeclName _check` and rolls
        // the environment back after the command.
        context.allow_auxiliary_declarations = true;
        context.native = scope.native.clone();
        context.aux_names = Some(tactics::AuxNames::new(
            Name::from_components(["_check"]),
            false,
        ));
    }
    let mut query = query_in(syntax, name, &mut context, false)?;
    query.auxiliary_declarations = std::mem::take(&mut context.auxiliary_declarations);
    Ok(query)
}

fn query_in(
    syntax: &Syntax,
    name: Name,
    context: &mut Context,
    evaluate: bool,
) -> Result<ElaboratedCheck, NatDefinitionElabError> {
    let saved_unsafe = context.txn.allow_unsafe;
    context.txn.allow_unsafe = evaluate;
    let query = query_term(syntax, &name, context, evaluate);
    context.txn.allow_unsafe = saved_unsafe;
    let QueryTerm {
        term,
        level_params,
        section_variables,
        query_metavariables,
    } = query?;
    Ok(ElaboratedCheck {
        declaration: query_declaration(
            name,
            term,
            level_params,
            if evaluate {
                DefinitionSafety::Unsafe
            } else {
                DefinitionSafety::Safe
            },
        ),
        section_variables,
        query_metavariables,
        auxiliary_declarations: Vec::new(),
    })
}

/// [`query_elaboration`], whose completed elaboration publishes its deprecated uses.
fn query_term(
    syntax: &Syntax,
    name: &Name,
    context: &mut Context,
    evaluate: bool,
) -> Result<QueryTerm, NatDefinitionElabError> {
    let query = query_elaboration(syntax, name, context, evaluate)?;
    context.publish_deprecated_uses()?;
    context.flush_simp_arg_lints();
    Ok(query)
}

fn query_elaboration(
    syntax: &Syntax,
    name: &Name,
    context: &mut Context,
    evaluate: bool,
) -> Result<QueryTerm, NatDefinitionElabError> {
    if evaluate {
        let module = context
            .source_scope
            .source_module
            .clone()
            .unwrap_or_default();
        context.diagnostic_declaration = Some(Name::str(
            Name::num(Name::from_components(["_private"]).append_core(&module), 0),
            "_eval",
        ));
    } else {
        let command = if syntax.kind() == Some(&parser_kind(&["Command", "synth"])) {
            "_synth_cmd"
        } else if syntax.kind() == Some(&Name::from_components(["Lean", "reduceCmd"])) {
            "_reduce"
        } else {
            "_check"
        };
        context.diagnostic_declaration = Some(Name::from_components([command]));
    }
    let expanded = context.expand_match_alternatives(syntax)?;
    let syntax = expanded.as_ref();
    if !name.parent().is_anonymous() || !matches!(name.leaf_view(), LeafView::Num(_)) {
        return Err(if evaluate {
            NatDefinitionElabError::InvalidGeneratedEvaluationName
        } else {
            NatDefinitionElabError::InvalidGeneratedCheckName
        });
    }
    // The scope's universes (`universe u`) and those its `variable`s bound name levels in a
    // query, as in a declaration header without explicit universe parameters.
    if !evaluate {
        context.declare_levels(&Syntax::node(Name::from_components(["null"]), vec![]))?;
    }
    // `#synth C` (`elabSynth`, Lean/Elab/BuiltinCommand.lean:506): `C` elaborated with no
    // expected type, its pending instances synthesized, then an instance of `C` synthesized.
    // The candidate is that instance at type `C`; the caller prints the instance alone.
    let synth = parser_kind(&["Command", "synth"]);
    if !evaluate && syntax.kind() == Some(&synth) {
        let parts = expect_node(syntax, &synth, 2, "Lean.Parser.Command.synth")?;
        expect_atom(&parts[0], "#synth", "synth keyword")?;
        let class = context.term(&parts[1], None)?;
        context.resolve_instances(true)?;
        let class = context.instantiate(&class.value)?;
        let hole = context.instance_hole(class.clone())?;
        if let Err(mut error) = context.resolve_instances(true) {
            if let NatDefinitionElabError::Inference(
                SourceInferenceError::InstanceSynthesisRequired(Some(failure)),
            ) = &mut error
            {
                failure.explicit_synth = true;
            }
            return Err(error);
        }
        context.complete_local_functions()?;
        let mut term = context.finish(Typed {
            value: hole,
            type_: class,
        })?;
        // `synthInstance` enters the class's telescope first (`forallTelescopeReducing`): for a
        // class that unfolds to a function type (`DecidableEq (Nat × Nat)`), the instance found
        // is applied to the telescope's locals and abstracted again with `etaReduce := true`
        // (`tryResolve`). That reduces back to the instance itself (`instDecidableEqI4`, elab/9541)
        // unless the instance still had subgoals then, its instance arguments, whose holes
        // depend on the locals: `fun a b => instDecidableEqProd a b` (elab/typeclass_easy).
        let has_subgoals = {
            let mut head = &term.value;
            let mut arity = 0_usize;
            while let ExprNode::App { f, .. } = head.node() {
                arity += 1;
                head = f;
            }
            let mut found = false;
            if let ExprNode::Const { name, .. } = head.node()
                && let Some(info) = context.txn.env.find(name)
            {
                let mut type_ = info.constant_val().type_.clone();
                for _ in 0..arity {
                    let ExprNode::ForallE {
                        binder_info, body, ..
                    } = type_.node()
                    else {
                        break;
                    };
                    found |= *binder_info == BinderInfo::InstImplicit;
                    let body = body.clone();
                    type_ = body;
                }
            }
            found
        };
        let unfolded = context.whnf_with_transparency(
            &term.type_,
            UnificationTransparency::Abbreviations,
            false,
        )?;
        let mut binders = Vec::new();
        let mut cursor = &unfolded;
        while let ExprNode::ForallE {
            binder_name,
            binder_type,
            body,
            binder_info,
        } = cursor.node()
        {
            binders.push((binder_name.clone(), binder_type.clone(), *binder_info));
            cursor = body;
        }
        if has_subgoals && !binders.is_empty() {
            let count =
                u32::try_from(binders.len()).map_err(|_| failure(SourceInferenceError::Scope))?;
            let mut value = term.value.clone();
            for index in (0..count).rev() {
                value = Expr::app(
                    value,
                    Expr::bvar(index).map_err(|_| failure(SourceInferenceError::Scope))?,
                );
            }
            for (name, domain, info) in binders.into_iter().rev() {
                value = Expr::lam(name, domain, value, info);
            }
            term.value = value;
        }
        return context.close_query_section(term, Vec::new(), 0);
    }
    // `#reduce e` (`elabReduce`, Lean/Elab/BuiltinCommand.lean:459): `e` elaborated with no
    // expected type, its universe holes made parameters, then its normal form
    // (`Meta.reduce`), which the candidate states at `e`'s type and the caller prints alone.
    let reduce = Name::from_components(["Lean", "reduceCmd"]);
    if !evaluate && syntax.kind() == Some(&reduce) {
        let parts = expect_node(syntax, &reduce, 3, "Lean.reduceCmd")?;
        expect_atom(&parts[0], "#reduce", "reduce keyword")?;
        let config = reduce_config(&parts[1])?;
        let term = context.term(&parts[2], None)?;
        context.complete_local_functions()?;
        let level_params = context.generalize_level_mvars(&term)?;
        let term = context.finish(term)?;
        let value = context.meta_reduce(&term.value, config)?;
        return context.close_query_section(
            Typed {
                value,
                type_: term.type_,
            },
            level_params,
            0,
        );
    }
    // `#print` (`Lean/Elab/Print.lean`): its identifier or string is elaborated as `#check`
    // elaborates a term, and the caller prints from the constant or literal the candidate is.
    let printed = (!evaluate)
        .then(|| {
            ["print", "printSig", "printAxioms", "printEqns"]
                .into_iter()
                .find(|form| syntax.kind() == Some(&parser_kind(&["Command", form])))
        })
        .flatten();
    let argument = match printed {
        Some(form) => {
            let arity = if form == "print" { 2 } else { 3 };
            let parts = expect_node(
                syntax,
                &parser_kind(&["Command", form]),
                arity,
                "Lean.Parser.Command.print",
            )?;
            expect_atom(&parts[0], "#print", "print keyword")?;
            &parts[arity - 1]
        }
        None => {
            let (command, keyword, expected) = if evaluate {
                if syntax.kind() == Some(&parser_kind(&["Command", "evalBang"])) {
                    ("evalBang", "#eval!", "Lean.Parser.Command.evalBang")
                } else {
                    ("eval", "#eval", "Lean.Parser.Command.eval")
                }
            } else {
                ("check", "#check", "Lean.Parser.Command.check")
            };
            let parts = expect_node(syntax, &parser_kind(&["Command", command]), 2, expected)?;
            expect_atom(&parts[0], keyword, "query keyword")?;
            &parts[1]
        }
    };
    // `#check id` and `#print id` (`elabCheckCore`, vendored `Lean/Elab/BuiltinCommand.lean:434-443`;
    // `elabPrint`, `Lean/Elab/Print.lean`): an identifier `realizeGlobalConstWithInfos` resolves
    // to a constant names that constant, which is not elaborated as a term. Elaborating it would
    // fill a trailing optional parameter's default and eta-expand over the parameters before it
    // (`fun n => f n 3`), or leave an implicit argument unresolved.
    let global = if evaluate {
        None
    } else {
        context.global_constant_query(argument)?
    };
    let mut term = match global {
        Some(term) => term,
        None => {
            // `#print c` and `#check c` name a global constant without elaborating it
            // (`realizeGlobalConstWithInfos`, `elabCheckCore`), so they check no deprecation.
            let names_constant = printed.is_some()
                || (!evaluate
                    && matches!(argument, Syntax::Ident { val, .. }
                        if context.txn.lctx.find_by_user_name(val).is_none()
                            && context
                                .resolve_source_name(val)
                                .ok()
                                .flatten()
                                .is_some_and(|name| context.txn.env.contains(&name))));
            let check_deprecated = context.check_deprecated;
            context.check_deprecated = check_deprecated && !names_constant;
            let term = context.term(argument, None);
            context.check_deprecated = check_deprecated;
            match term {
                Ok(term) => term,
                Err(NatDefinitionElabError::Inference(SourceInferenceError::UnknownConstant(
                    name,
                ))) if printed.is_some() => {
                    return Err(failure(SourceInferenceError::UnknownMemberConstant(name)));
                }
                Err(NatDefinitionElabError::Inference(
                    SourceInferenceError::UnknownConstantAt { name, offset, .. },
                )) if printed.is_some() => {
                    return Err(failure(match offset {
                        Some(offset) => {
                            SourceInferenceError::UnknownMemberConstantAt { name, offset }
                        }
                        None => SourceInferenceError::UnknownMemberConstant(name),
                    }));
                }
                Err(error) => return Err(error),
            }
        }
    };
    if evaluate {
        let (head, explicit) = context.explicit_application_head(argument)?;
        if !explicit
            && (matches!(head, Syntax::Ident { .. })
                || head.kind() == Some(&parser_kind(&["Term", "explicitUniv"])))
        {
            // The pin elaborates an identifier through `elabAppArgs`, even
            // with no written arguments, and synthesizes its instance binders
            // (`Lean/Elab/App.lean`, `elabAtom`/`processInstImplicitArg`).
            // A bare `#eval selected` must evaluate the selected dictionary's
            // value. Do not guess ordinary implicit parameters or apply a
            // function's explicit arguments; `@selected` stays explicit.
            term = context.insert_implicits(term, ImplicitInsertion::InstanceQuery)?;
        }
    }
    context.complete_local_functions()?;
    // The pin allows unresolved inference metavariables in `#check` output. Close them
    // into parameters of this scratch candidate before generalizing universes, so their
    // dependent types are checked as well. Executable terms and declarations remain closed.
    let (term, query_metavariables) = if !evaluate && printed.is_none() {
        context.close_query_metavariables(term)?
    } else {
        (term, 0)
    };
    // `#check` generalizes universe metavariables the term leaves open to fresh
    // parameters `u_1`, `u_2`, … (the pin's `levelMVarToParam`), so `#check @List.map`
    // has a type; `#eval` needs a closed, concrete term and keeps the refusal.
    let level_params = if evaluate {
        Vec::new()
    } else {
        context.generalize_level_mvars(&term)?
    };
    let term = context.finish(term)?;
    // `#eval` compiles its term (`codegen.rs`); `#check` does not.
    if evaluate {
        context.check_compiled_recursors(&term)?;
        return Ok(QueryTerm {
            term,
            level_params,
            section_variables: Vec::new(),
            query_metavariables,
        });
    }
    context.close_query_section(term, level_params, query_metavariables)
}

impl Context {
    /// The constant a query identifier names, at fresh universe levels, when it names one: no
    /// local of that name, and resolution in this scope finds exactly one declaration. Anything
    /// else (a local, an ambiguous name, `x.f` field access) is elaborated as a term instead, as
    /// the pin does when `realizeGlobalConstWithInfos` throws.
    fn global_constant_query(
        &mut self,
        syntax: &Syntax,
    ) -> Result<Option<Typed>, NatDefinitionElabError> {
        let Syntax::Ident { val: name, .. } = syntax else {
            return Ok(None);
        };
        if name.is_anonymous() || name.has_macro_scopes() {
            return Ok(None);
        }
        if self.txn.lctx.find_by_user_name(name).is_some() {
            return Ok(None);
        }
        let (resolved, explicit_target) = self.resolve_unambiguous_identifier_name(syntax)?;
        let Some(resolved) = resolved else {
            return Ok(None);
        };
        if crate::seed::protected::source_unreachable(&resolved)
            || !self.txn.env.contains(&resolved)
            || (!explicit_target && self.txn.lctx.find_by_user_name(&resolved).is_some())
        {
            return Ok(None);
        }
        self.constant(&resolved).map(Some)
    }

    /// Make a query's unresolved inference holes explicit parameters of its scratch
    /// candidate. Nothing is assigned in the elaborator's metavariable context and no
    /// assumption is added to the environment: both checkers review the whole telescope.
    /// Dependencies come first, including holes occurring only in another hole's type.
    fn close_query_metavariables(
        &mut self,
        term: Typed,
    ) -> Result<(Typed, usize), NatDefinitionElabError> {
        if let Some(error) = self.postponed_application_errors.first() {
            return Err(error.clone());
        }
        self.resolve_instances(true)?;
        self.resume_postponed_eliminators(true)?;
        self.flush(true)?;
        let mut term = Typed {
            value: self.instantiate(&term.value)?,
            type_: self.instantiate(&term.type_)?,
        };
        let mut roots = self.txn.mvars.collect_mvars(&term.value);
        roots.extend(self.txn.mvars.collect_mvars(&term.type_));
        let ordered = self.source_capture_goal_order(&roots)?;
        let mut replacements = crate::mvar::MetavarStore::new();
        let mut parameters = Vec::new();
        for id in ordered {
            self.tick()?;
            let declaration = self
                .txn
                .mvars
                .get_decl(&id)
                .cloned()
                .ok_or_else(|| failure(SourceInferenceError::Scope))?;
            // Synthetic proof obligations and failed instance searches are not query
            // parameters. They retain their ordinary error or capability outcome.
            if declaration.kind != MetavarKind::Natural {
                return Err(failure(SourceInferenceError::UnresolvedHoles {
                    count: roots.len(),
                }));
            }
            let type_ = replacements.instantiate(&self.instantiate(&declaration.type_)?);
            if type_.has_expr_mvar() {
                return Err(failure(SourceInferenceError::UnresolvedHoles {
                    count: self.txn.mvars.collect_mvars(&type_).len(),
                }));
            }
            let name = self.fresh_name()?;
            let parameter = FVarId(name.clone());
            replacements.declare(
                id.clone(),
                declaration.user_name,
                type_.clone(),
                LocalContext::new(),
                MetavarKind::Natural,
                0,
                None,
            );
            replacements
                .assign(
                    id,
                    Expr::fvar(parameter.clone()),
                    AssignmentJustification::SyntheticHole,
                )
                .map_err(|error| {
                    failure(SourceInferenceError::Unification(Box::new(
                        UnificationError::Metavariable(error),
                    )))
                })?;
            parameters.push((parameter, name, type_));
        }
        term.value = replacements.instantiate(&term.value);
        term.type_ = replacements.instantiate(&term.type_);
        let count = parameters.len();
        for (id, name, domain) in parameters.into_iter().rev() {
            self.tick()?;
            term.value = term
                .value
                .abstract_fvar(&id, 0)
                .map_err(|_| failure(SourceInferenceError::Scope))?;
            term.type_ = term
                .type_
                .abstract_fvar(&id, 0)
                .map_err(|_| failure(SourceInferenceError::Scope))?;
            term.value = Expr::lam(
                name.clone(),
                domain.clone(),
                term.value,
                BinderInfo::Default,
            );
            term.type_ = Expr::forall_e(name, domain, term.type_, BinderInfo::Default);
        }
        Ok((term, count))
    }

    /// The pin elaborates `#check` and `#synth` with every section variable in the local
    /// context (`runTermElabM`, vendored `Lean/Elab/Command.lean`) and prints the term with
    /// those variables as they are named there. The candidate here is closed over the variables
    /// its term uses, outermost first, as a definition's value is, so the kernel can check it;
    /// the caller opens the binders again to print. `level_params` gains the scope universes
    /// (`universe u`) the closed term uses. Returns the closed variables' positions in the
    /// scope's `variable` list.
    fn close_query_section(
        &mut self,
        mut term: Typed,
        mut level_params: Vec<Name>,
        query_metavariables: usize,
    ) -> Result<QueryTerm, NatDefinitionElabError> {
        let section = self.section_parameters(&[term.value.clone(), term.type_.clone()], false)?;
        let declared = self.source_scope.variables.locals().decls();
        let positions = section
            .iter()
            .map(|local| {
                declared
                    .iter()
                    .position(|declared| declared.id == local.id)
                    .ok_or_else(|| failure(SourceInferenceError::Scope))
            })
            .collect::<Result<Vec<_>, _>>()?;
        for local in section.into_iter().rev() {
            let LocalDecl {
                id,
                user_name: name,
                type_: domain,
                binder_info: style,
                ..
            } = local;
            let domain = self.instantiate(&domain)?;
            term.value = term
                .value
                .abstract_fvar(&id, 0)
                .map_err(|_| failure(SourceInferenceError::Scope))?;
            term.type_ = term
                .type_
                .abstract_fvar(&id, 0)
                .map_err(|_| failure(SourceInferenceError::Scope))?;
            term.value = Expr::lam(name.clone(), domain.clone(), term.value, style);
            term.type_ = Expr::forall_e(name, domain, term.type_, style);
        }
        let term = self.finish(term)?;
        if term.value.has_fvar() || term.type_.has_fvar() {
            return Err(failure(SourceInferenceError::Scope));
        }
        for level in self.declaration_levels(&[term.type_.clone(), term.value.clone()])? {
            if !level_params.contains(&level) {
                level_params.push(level);
            }
        }
        Ok(QueryTerm {
            term,
            level_params,
            section_variables: positions,
            query_metavariables,
        })
    }
}

/// `#reduce`'s options (`reduceConfig := many(colGt atomic(" (" ident " := ") term ")")`), each a
/// boolean written `true` or `false`. Every other option keeps the pin's default, and naming one is
/// refused, as is a value this engine does not read.
fn reduce_config(syntax: &Syntax) -> Result<reduce::ReduceConfig, NatDefinitionElabError> {
    let parts = expect_node(
        syntax,
        &Name::from_components(["Lean", "reduceConfig"]),
        1,
        "Lean.reduceConfig",
    )?;
    let mut config = reduce::ReduceConfig::default();
    for item in expect_null_args(&parts[0], "reduce options")? {
        let item_args = match item {
            Syntax::Node { kind, args, .. }
                if *kind == Name::from_components(["group"])
                    || *kind == fln_parse::state::null_kind() =>
            {
                args.as_slice()
            }
            _ => {
                return Err(NatDefinitionElabError::UnexpectedSyntax {
                    expected: "reduce option",
                });
            }
        };
        let [
            open,
            Syntax::Ident { val: name, .. },
            assign,
            Syntax::Ident { val: value, .. },
            close,
        ] = item_args
        else {
            return Err(NatDefinitionElabError::UnexpectedSyntax {
                expected: "a #reduce option written `(name := true)` or `(name := false)`",
            });
        };
        expect_atom(open, "(", "reduce option bracket")?;
        expect_atom(assign, ":=", "reduce option assignment")?;
        expect_atom(close, ")", "reduce option bracket")?;
        let value = match value.to_display_string().as_str() {
            "true" => true,
            "false" => false,
            _ => {
                return Err(NatDefinitionElabError::UnexpectedSyntax {
                    expected: "a #reduce option written `(name := true)` or `(name := false)`",
                });
            }
        };
        match name.to_display_string().as_str() {
            "types" => config.types = value,
            "proofs" => config.proofs = value,
            "implicits" => config.implicits = value,
            _ => {
                return Err(NatDefinitionElabError::UnexpectedSyntax {
                    expected: "a #reduce option among `types`, `proofs` and `implicits`",
                });
            }
        }
    }
    Ok(config)
}

fn query_declaration(
    name: Name,
    term: Typed,
    level_params: Vec<Name>,
    safety: DefinitionSafety,
) -> Declaration {
    Declaration::Defn(DefinitionVal {
        base: ConstantVal {
            name: name.clone(),
            level_params,
            type_: term.type_,
        },
        value: term.value,
        hints: ReducibilityHints::Regular(1),
        safety,
        all: vec![name],
    })
}

/// Registration requested by a canonical named source instance. The caller must
/// still obtain ordinary declaration admission before installing this metadata.
/// Use [`instance_registration_is_scoped`] to select namespace registration.
/// [`instance_registration_is_local`] instead requests a lexical selection;
/// its registration must never enter the persistent environment journal.
pub fn instance_registration(
    syntax: &Syntax,
) -> Result<Option<(Name, u32)>, NatDefinitionElabError> {
    instance_command::registration(syntax)
}

/// Chronological global default-instance priorities requested by a declaration.
/// Apply these only to the actual name returned by ordinary checked admission.
pub fn default_instance_registration(syntax: &Syntax) -> Result<Vec<u32>, NatDefinitionElabError> {
    instance_command::default_registration(syntax)
}

/// Whether an instance command requests namespace-scoped registration. Read
/// alongside [`instance_registration`]; after admission, register in the current
/// source namespace, which need not be the qualified declaration name's parent.
pub fn instance_registration_is_scoped(syntax: &Syntax) -> Result<bool, NatDefinitionElabError> {
    instance_command::is_scoped(syntax)
}

/// Whether an instance command requests registration in its lexical source
/// scope. The checked named declaration itself survives the end of that scope.
pub fn instance_registration_is_local(syntax: &Syntax) -> Result<bool, NatDefinitionElabError> {
    instance_command::is_local(syntax)
}

/// `declModifiers`' `protected` slot: docComment, attributes, visibility, then
/// `protected` (vendored `src/Lean/Parser/Command.lean`, `declModifiers`).
const PROTECTED_SLOT: usize = 3;
pub(super) const NONCOMPUTABLE_SLOT: usize = 4;

/// `declModifiers`' doc comment slot: empty, or the pin's `docComment` node. A docstring adds
/// no declaration and no meaning the kernel sees; the reference-manual links the pin validates
/// were checked when the command was partitioned.
pub(crate) fn doc_comment_slot(slot: &Syntax) -> Result<(), NatDefinitionElabError> {
    match expect_null_args(slot, "doc comment")? {
        [] => Ok(()),
        [doc] => {
            let parts = expect_node(
                doc,
                &parser_kind(&["Command", "docComment"]),
                2,
                "doc comment",
            )?;
            expect_atom(&parts[0], "/--", "doc comment opener")?;
            Ok(())
        }
        _ => Err(NatDefinitionElabError::UnexpectedSyntax {
            expected: "one doc comment",
        }),
    }
}

/// Whether a `protected` slot is set: empty, or exactly one
/// `Lean.Parser.Command.protected` node holding the keyword.
fn protected_slot(slot: &Syntax) -> Result<bool, NatDefinitionElabError> {
    match expect_null_args(slot, "protected modifier")? {
        [] => Ok(false),
        [modifier] => {
            let parts = expect_node(
                modifier,
                &parser_kind(&["Command", "protected"]),
                1,
                "protected modifier",
            )?;
            expect_atom(&parts[0], "protected", "protected keyword")?;
            Ok(true)
        }
        _ => Err(NatDefinitionElabError::UnexpectedSyntax {
            expected: "one protected modifier",
        }),
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum ComputeModifier {
    Normal,
    Noncomputable,
    Meta,
}

pub(super) fn compute_modifier_slot(
    slot: &Syntax,
) -> Result<ComputeModifier, NatDefinitionElabError> {
    match expect_null_args(slot, "noncomputable modifier")? {
        [] => Ok(ComputeModifier::Normal),
        [modifier] => {
            if modifier.kind() == Some(&parser_kind(&["Command", "meta"])) {
                let parts = expect_node(
                    modifier,
                    &parser_kind(&["Command", "meta"]),
                    1,
                    "meta modifier",
                )?;
                expect_atom(&parts[0], "meta", "meta keyword")?;
                return Ok(ComputeModifier::Meta);
            }
            let parts = expect_node(
                modifier,
                &parser_kind(&["Command", "noncomputable"]),
                1,
                "noncomputable modifier",
            )?;
            expect_atom(&parts[0], "noncomputable", "noncomputable keyword")?;
            Ok(ComputeModifier::Noncomputable)
        }
        _ => Err(NatDefinitionElabError::UnexpectedSyntax {
            expected: "one noncomputable modifier",
        }),
    }
}

/// The slot of a declaration that may be `meta` but not `noncomputable`. `meta` is no elaboration
/// rule: [`scope::SourceScope::for_declaration`] reports it to the caller that records it.
pub(super) fn meta_slot(
    slot: &Syntax,
    expected: &'static str,
) -> Result<(), NatDefinitionElabError> {
    match compute_modifier_slot(slot)? {
        ComputeModifier::Normal | ComputeModifier::Meta => Ok(()),
        ComputeModifier::Noncomputable => {
            Err(NatDefinitionElabError::UnexpectedSyntax { expected })
        }
    }
}

/// Whether a `noncomputable` slot is set: empty, or exactly one
/// `Lean.Parser.Command.noncomputable` node holding the keyword.
pub(super) fn noncomputable_slot(slot: &Syntax) -> Result<bool, NatDefinitionElabError> {
    match expect_null_args(slot, "noncomputable modifier")? {
        [] => Ok(false),
        [modifier] => {
            let parts = expect_node(
                modifier,
                &parser_kind(&["Command", "noncomputable"]),
                1,
                "noncomputable modifier",
            )?;
            expect_atom(&parts[0], "noncomputable", "noncomputable keyword")?;
            Ok(true)
        }
        _ => Err(NatDefinitionElabError::UnexpectedSyntax {
            expected: "one noncomputable modifier",
        }),
    }
}

/// The requested name of a noncomputable definition, abbreviation, instance or opaque.
/// These declarations are checked but never compiled (the pin's `noncomputableExt`,
/// vendored `src/Lean/Compiler/NoncomputableAttr.lean`). As for [`instance_registration`],
/// an anonymous name requests the instance name generated by elaboration: the caller must
/// take that exact name from the completed council admission, never publish the placeholder.
/// A `noncomputable example` declares nothing. An explicit `noncomputable theorem` is the
/// pin's error "'theorem' subsumes 'noncomputable'"; a proof-valued instance is allowed.
pub fn noncomputable_registration(syntax: &Syntax) -> Result<Option<Name>, NatDefinitionElabError> {
    let declaration = expect_node(
        syntax,
        &parser_kind(&["Command", "declaration"]),
        2,
        "declaration",
    )?;
    let modifiers = expect_node(
        &declaration[0],
        &parser_kind(&["Command", "declModifiers"]),
        7,
        "declaration modifiers",
    )?;
    if compute_modifier_slot(&modifiers[NONCOMPUTABLE_SLOT])? != ComputeModifier::Noncomputable {
        return Ok(None);
    }
    let kind = |name: &str| declaration[1].kind() == Some(&parser_kind(&["Command", name]));
    if kind("example") {
        return Ok(None);
    }
    if kind("theorem") {
        return Err(NatDefinitionElabError::UnexpectedSyntax {
            expected: "a computable theorem ('theorem' subsumes 'noncomputable')",
        });
    }
    if kind("instance") {
        return instance_command::registration(syntax)
            .map(|registration| registration.map(|(name, _)| name));
    }
    if !kind("definition") && !kind("abbrev") && !kind("opaque") {
        return Err(NatDefinitionElabError::UnexpectedSyntax {
            expected: "a noncomputable `def`, `abbrev`, `instance`, `opaque` or `example`",
        });
    }
    let Syntax::Node { args, .. } = &declaration[1] else {
        return Err(NatDefinitionElabError::UnexpectedSyntax {
            expected: "named declaration",
        });
    };
    let id = expect_node(
        args.get(1)
            .ok_or(NatDefinitionElabError::UnexpectedSyntax {
                expected: "declaration id",
            })?,
        &parser_kind(&["Command", "declId"]),
        2,
        "declaration id",
    )?;
    match &id[0] {
        Syntax::Ident { val, .. } if !val.is_anonymous() => Ok(Some(val.clone())),
        _ => Err(NatDefinitionElabError::AnonymousDeclarationName),
    }
}

/// The name a `protected` definition, theorem or instance is written with, if
/// the command is one. The caller derives the full name from the scope, as for
/// [`instance_registration`], and tags it in the protected-declaration journal
/// only once the council has admitted the declaration. The pin tags it in
/// `applyVisibility` (vendored `src/Lean/Elab/DeclModifiers.lean`).
pub fn protected_registration(syntax: &Syntax) -> Result<Option<Name>, NatDefinitionElabError> {
    let declaration = expect_node(
        syntax,
        &parser_kind(&["Command", "declaration"]),
        2,
        "declaration",
    )?;
    let modifiers = expect_node(
        &declaration[0],
        &parser_kind(&["Command", "declModifiers"]),
        7,
        "declaration modifiers",
    )?;
    if !protected_slot(&modifiers[PROTECTED_SLOT])? {
        return Ok(None);
    }
    let instance = matches!(&declaration[1], Syntax::Node { kind, .. }
        if kind == &parser_kind(&["Command", "instance"]));
    let id = if instance {
        instance_command::parts(&declaration[1])?
            .id
            .cloned()
            .ok_or(NatDefinitionElabError::AnonymousDeclarationName)?
    } else {
        let Syntax::Node { args, .. } = &declaration[1] else {
            return Err(NatDefinitionElabError::UnexpectedSyntax {
                expected: "named declaration",
            });
        };
        args.get(1)
            .cloned()
            .ok_or(NatDefinitionElabError::UnexpectedSyntax {
                expected: "declaration id",
            })?
    };
    let id = expect_node(
        &id,
        &parser_kind(&["Command", "declId"]),
        2,
        "declaration id",
    )?;
    match &id[0] {
        Syntax::Ident { val, .. } if !val.is_anonymous() => Ok(Some(val.clone())),
        _ => Err(NatDefinitionElabError::AnonymousDeclarationName),
    }
}

pub use inductive::{
    SourceInductive, class_inductive_registration, elaborate_inductive, is_inductive,
    protected_constructor_registrations,
};
/// A source record/class expands to a block and projections, not one definition.
/// These are untrusted candidates. The caller must admit the whole sequence
/// before registering the class or exposing any successor.
pub use record::{SourceRecord, elaborate_record, is_record};

#[cfg(test)]
mod conversion_tests;

/// The name a `where` declaration binds: `letRecDecl` → `letDecl` → `letIdDecl` or
/// `letEqnsDecl` → `letId`.
fn where_declaration_name(declaration: &Syntax) -> Option<&Name> {
    let Syntax::Node { args, .. } = declaration else {
        return None;
    };
    let Some(Syntax::Node { args: decl, .. }) = args.get(2) else {
        return None;
    };
    let Some(Syntax::Node { args: inner, .. }) = decl.first() else {
        return None;
    };
    let Some(Syntax::Node { args: id, .. }) = inner.first() else {
        return None;
    };
    match id.first() {
        Some(Syntax::Ident { val, .. }) => Some(val),
        _ => None,
    }
}

/// The order to nest a `where` block's declarations in, outermost first. The pin expands the
/// block to one `let rec d₁, d₂, …; body` group, every declaration in scope of every other
/// (`expandWhereDecls`, vendored `Lean/Elab/Binders.lean:472-476`), so `loop` may call a
/// `swap` declared after it. Nested one by one, a declaration sees only those outside it: a
/// declaration another one names goes first, and otherwise source order holds. Declarations
/// naming each other keep their source order, mutual recursion this nesting cannot express.
fn where_dependency_order(declarations: &[Syntax]) -> Vec<usize> {
    let names: Vec<Option<&Name>> = declarations.iter().map(where_declaration_name).collect();
    let mut uses = vec![Vec::new(); declarations.len()];
    for (index, declaration) in declarations.iter().enumerate() {
        let mut pending = vec![declaration];
        while let Some(node) = pending.pop() {
            match node {
                Syntax::Ident { val, .. } => {
                    for (other, name) in names.iter().enumerate() {
                        if other != index && *name == Some(val) && !uses[index].contains(&other) {
                            uses[index].push(other);
                        }
                    }
                }
                Syntax::Node { args, .. } => pending.extend(args),
                _ => {}
            }
        }
    }
    let mut placed = vec![false; declarations.len()];
    let mut order = Vec::with_capacity(declarations.len());
    while order.len() < declarations.len() {
        let ready = (0..declarations.len())
            .find(|&index| !placed[index] && uses[index].iter().all(|&other| placed[other]));
        let Some(index) = ready.or_else(|| (0..declarations.len()).find(|&index| !placed[index]))
        else {
            break;
        };
        placed[index] = true;
        order.push(index);
    }
    order
}

/// `body` under the `let rec` declarations of a `Term.whereDecls` block, ordered by
/// [`where_dependency_order`], the first outermost, together with its optional
/// `where ... finally` tactic sequence (`Option<Option<&Syntax>>`: `None` when no `finally`
/// clause is present, `Some(Some(tacticSeq))` when a tactic sequence is present, and
/// `Some(None)` for a bare `where finally` with no tactic).
fn where_body<'a>(
    where_decls: &'a Syntax,
    body: &Syntax,
) -> Result<(Syntax, Option<Option<&'a Syntax>>), NatDefinitionElabError> {
    let parts = expect_node(
        where_decls,
        &parser_kind(&["Term", "whereDecls"]),
        3,
        "where declarations",
    )?;
    expect_atom(&parts[0], "where", "where keyword")?;
    let finally = match expect_null_args(&parts[2], "where finally clause")? {
        [] => None,
        [where_finally] => {
            let wf_parts = expect_node(
                where_finally,
                &parser_kind(&["Term", "whereFinally"]),
                3,
                "where finally",
            )?;
            expect_atom(&wf_parts[0], "finally", "finally keyword")?;
            // Matches `mkWhereFinallyView` (vendored Lean/Elab/WhereFinally.lean:30-31):
            // named sub-sections `| sectionName => ...` are not supported.
            expect_empty_null(&wf_parts[2], "where finally subsections")?;
            let tactic = match expect_null_args(&wf_parts[1], "where finally tactic")? {
                [] => None,
                [tactic] => Some(tactic),
                _ => return Err(failure(SourceInferenceError::Scope)),
            };
            Some(tactic)
        }
        _ => return Err(failure(SourceInferenceError::Scope)),
    };
    let items = expect_null_args(&parts[1], "where declaration list")?;
    let mut declarations = Vec::new();
    for (index, item) in items.iter().enumerate() {
        if index % 2 == 1 {
            expect_empty_null(item, "where declaration separator")?;
        } else {
            expect_node(
                item,
                &parser_kind(&["Term", "letRecDecl"]),
                4,
                "where declaration",
            )?;
            declarations.push(item.clone());
        }
    }
    let null = |args: Vec<Syntax>| Syntax::node(Name::from_components(["null"]), args);
    let atom = |text: &str| Syntax::atom(fln_syntax::source::SourceInfo::None, text);
    let mut result = body.clone();
    let order = where_dependency_order(&declarations);
    for declaration in order
        .into_iter()
        .rev()
        .map(|index| declarations[index].clone())
    {
        result = Syntax::node(
            parser_kind(&["Term", "letrec"]),
            vec![
                Syntax::node(
                    Name::str(Name::anonymous(), "group"),
                    vec![atom("let"), atom("rec")],
                ),
                Syntax::node(
                    parser_kind(&["Term", "letRecDecls"]),
                    vec![null(vec![declaration])],
                ),
                null(Vec::new()),
                result,
            ],
        );
    }
    Ok((result, finally))
}

/// `instance … where fields` (`Command.whereStructInst`) as the structure instance
/// `{ fields }` it elaborates to. The ordinary field expansion subsequently lowers
/// method binders and result annotations, for both `where` and record literals.
/// A field defined by equations, `f | p => e …` (`structInstFieldEqns`), as the field
/// `f := fun | p => e …`, which the pattern-lambda lowering reads; any other field unchanged.
fn field_equations_as_lambda(field: &Syntax) -> Syntax {
    let Syntax::Node { kind, args, .. } = field else {
        return field.clone();
    };
    let Some(Syntax::Node { args: payload, .. }) = args.get(1) else {
        return field.clone();
    };
    let [
        binders,
        annotation,
        Syntax::Node {
            kind: definition,
            args: equations,
            ..
        },
    ] = payload.as_slice()
    else {
        return field.clone();
    };
    if definition != &parser_kind(&["Term", "structInstFieldEqns"])
        || equations.len() != 2
        || !matches!(&equations[0], Syntax::Node { args, .. } if args.is_empty())
    {
        return field.clone();
    }
    let null = |args: Vec<Syntax>| Syntax::node(Name::from_components(["null"]), args);
    let atom = |text: &str| Syntax::atom(fln_syntax::source::SourceInfo::None, text);
    let lambda = Syntax::node(
        parser_kind(&["Term", "fun"]),
        vec![atom("fun"), equations[1].clone()],
    );
    let value = Syntax::node(
        parser_kind(&["Term", "structInstFieldDef"]),
        vec![atom(":="), null(Vec::new()), lambda],
    );
    Syntax::node(
        kind.clone(),
        vec![
            args[0].clone(),
            null(vec![binders.clone(), annotation.clone(), value]),
        ],
    )
}

fn where_struct_instance(syntax: &Syntax) -> Result<(Syntax, &Syntax), NatDefinitionElabError> {
    let parts = expect_node(
        syntax,
        &parser_kind(&["Command", "whereStructInst"]),
        3,
        "instance where block",
    )?;
    expect_atom(&parts[0], "where", "instance where keyword")?;
    let fields = expect_node(
        &parts[1],
        &parser_kind(&["Term", "structInstFields"]),
        1,
        "instance fields",
    )?;
    let items = expect_null_args(&fields[0], "instance field list")?;
    let null = |args: Vec<Syntax>| Syntax::node(Name::from_components(["null"]), args);
    let atom = |text: &str| Syntax::atom(fln_syntax::source::SourceInfo::None, text);
    let mut rows = Vec::with_capacity(items.len());
    for (index, item) in items.iter().enumerate() {
        if index % 2 == 1 {
            expect_empty_null(item, "instance field separator")?;
            rows.push(atom(","));
            continue;
        }
        expect_node(
            item,
            &parser_kind(&["Term", "structInstField"]),
            2,
            "instance field",
        )?;
        rows.push(field_equations_as_lambda(item));
    }
    Ok((
        Syntax::node(
            parser_kind(&["Term", "structInst"]),
            vec![
                atom("{"),
                null(Vec::new()),
                Syntax::node(parser_kind(&["Term", "structInstFields"]), vec![null(rows)]),
                Syntax::node(
                    parser_kind(&["Term", "optEllipsis"]),
                    vec![null(Vec::new())],
                ),
                null(Vec::new()),
                atom("}"),
            ],
        ),
        &parts[2],
    ))
}

#[cfg(test)]
mod reduce_config_tests {
    use super::*;

    #[test]
    fn reduce_config_reads_pinned_group_nodes_from_unified_parser() {
        let parsed = fln_parse::parse_source_command(
            b"#reduce (types := true) (proofs := false) (implicits := true) 1",
        )
        .expect("unified parser accepts #reduce with boolean options");
        let Syntax::Node { args, .. } = parsed.syntax() else {
            panic!("expected Lean.reduceCmd node");
        };
        let config = reduce_config(&args[1]).expect("reduce_config accepts pin group nodes");
        assert!(config.types);
        assert!(!config.proofs);
        assert!(config.implicits);
    }
}
