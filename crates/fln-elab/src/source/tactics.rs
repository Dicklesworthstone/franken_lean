//! Native proof-state execution. Tactics construct candidate terms, not verdicts.
//!
//! `intro` records binders and closes them only after descendant goals are
//! solved. Abstracting a lambda around an unassigned child hole would hide its
//! context variables from substitution and leak free variables. Both tactic
//! sequences and application continuations use heap worklists instead.

use super::*;
mod ac;
pub(in crate::source) mod auxiliary;
pub(in crate::source) mod backtrack;
mod change;
mod congruence;
mod construct;
mod constructor_transport;
mod constructors;
mod context;
mod control;
mod conv;
mod custom_elim;
pub(in crate::source) mod decision;
pub(in crate::source) mod eliminate;
mod empty;
mod equality;
mod extensionality;
mod false_or_by_contra;
mod fun_ind;
mod grind;
mod guard;
mod guard_hyp;
pub(in crate::source) mod imported_macros;
mod index_equations;
mod introductions;
mod omega;
mod rcases;
mod refine;
mod relations;
mod rewrite;
pub(super) use rewrite::RewriteLocations;
mod search;
mod split;
mod trace;
mod trivial;
mod unfold;
pub(in crate::source) use auxiliary::{AuxLemmaCache, PrivateDeclState};
pub(in crate::source) use control::expansions::decreasing_trivial as decreasing_trivial_expansion;
pub(in crate::source) use decision::AuxNames;
pub(in crate::source) use fun_ind::FunIndCache;
pub(crate) use fun_ind::fun_ind_target;
pub(in crate::source) use refine::RefinementFrame;
pub(crate) use rewrite::CommonTables;
pub(in crate::source) use rewrite::SimpKeyCache;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TacticError {
    ExplicitFailure,
    /// `fail "message"`: the message is the error, as at the pin.
    FailedWith(String),
    /// The tactic given to `fail_if_success` succeeded (`evalFailIfSuccess`).
    FailIfSuccessSucceeded,
    /// A tactic this engine does not run, named by its syntax kind. Like a malformed script it
    /// is never caught by `first`/`try`: the pin would run it, and could succeed.
    UnsupportedTactic(Name),
    /// A closure or entry point whose declaration effects are not implemented.
    /// A successful fallback must not conceal a tactic the pin could execute.
    AuxLemmaUnsupported(&'static str),
    /// `guard_target`'s comparison failed (`evalGuardTarget`: "The main goal is … but was
    /// expected to be …").
    GuardTargetMismatch,
    /// `guard_expr`'s comparison failed (`evalGuardExpr`: "Failed: `a` is not … `b`").
    GuardExprMismatch,
    /// `guard_hyp` must refer to a local, not a constant or computed expression.
    GuardHypExpectedLocal,
    GuardHypTypeMismatch(Name),
    GuardHypValueMismatch(Name),
    GuardHypNotLet(Name),
    GuardHypMissingValue(Name),
    ExpectedGoal,
    ExpectedProposition,
    /// A non-identifier simp argument whose type does not conclude in a proposition (the
    /// pin's `checkTypeIsProp`).
    InvalidSimpTheorem,
    InvalidGrindParameter(String),
    /// A counterexample to the problem visible to grind, allowing fallback.
    GrindFailed,
    ReverseSimpExtension,
    ReverseSimproc(Name),
    DecisionNotTrue,
    DecideConflictingModes {
        native_tactic: bool,
    },
    /// `decide` on a goal that still mentions a local after its let-bound locals are unfolded
    /// (the pin's `preprocessPropToDecide`).
    DecideFreeVariables {
        proposition: Expr,
        locals: Vec<crate::lctx::LocalDecl>,
        lean_message: Option<String>,
        offset: Option<BytePos>,
    },
    /// Native execution returned `false`. The source door renders the
    /// proposition in the pin's diagnostic.
    NativeDecideFalse {
        tactic: Name,
        proposition: Expr,
        lean_message: Option<String>,
        offset: Option<BytePos>,
    },
    /// Compilation reached a dependency declared noncomputable.
    NativeDecideNoncomputable {
        tactic: Name,
        dependency: Name,
        offset: Option<BytePos>,
    },
    /// `decide`, with or without `+kernel`, on a proposition whose instance computes `false`.
    DecideFalse {
        proposition: Expr,
        lean_message: Option<String>,
        offset: Option<BytePos>,
    },
    /// `nativeEqTrue`'s refusal of a decision that still mentions a local or a metavariable,
    /// as an instance found in the local context does (vendored Lean/Meta/Native.lean:38-41).
    NativeDecideOpen {
        tactic: Name,
        decision: Expr,
        metavariables: bool,
    },
    NoGoals {
        offset: Option<BytePos>,
    },
    UnsolvedGoals {
        count: usize,
    },
    NoMatchingAssumption,
    InvalidSearchArguments(&'static str),
    SyntheticHoleOutsideRefine,
    IncompatibleSyntheticHole,
    /// `refine` left a `_` it made unassigned (the pin's "don't know how to synthesize
    /// placeholder", `logUnassignedAndAbort`).
    UnassignedNaturalHole,
    NoConstructor,
    ExpectedTwoConstructors,
    ApplyMismatch,
    ChangeMismatch,
    MalformedScript,
    ExpectedEquality,
    RewriteNoMatch,
    /// The goal over the rewritten term has no type (the pin's `check motive`).
    RewriteMotive,
    /// No equation theorem of the definition `rw [f]` names rewrites the goal (the pin's
    /// "Failed to rewrite using equation theorems for `f`", with its hint when there are
    /// several).
    RewriteEquations {
        declaration: Name,
        hint: bool,
    },
    UnfoldFailed(Name),
    /// `delta` changed none of its selected types (`evalDelta`, vendored
    /// src/Lean/Elab/Tactic/Delta.lean); `at` names the hypothesis that did not change.
    DeltaFailed {
        declarations: Vec<Name>,
        at: Option<Name>,
    },
    /// `unfold f` at an occurrence whose match the argument does not reduce. The pin rewrites
    /// it by `f`'s unfold equation to a `match` (vendored `Lean/Meta/Tactic/Unfold.lean`), which
    /// this engine's compiled recursor application does not stand for. Never caught by
    /// `first`/`try`: the pin's `unfold` succeeds there.
    UnfoldStuckMatch(Name),
    /// `split t` (`evalSplit`, vendored src/Lean/Elab/Tactic/Split.lean): a term to split is
    /// refused. `local` is the hypothesis a lone identifier names, which the pin's hint
    /// suggests `split at` instead.
    SplitTermUnsupported {
        local: Option<Name>,
    },
    /// `split at` more than one location, the goal among them when `goal`.
    SplitMultipleLocations {
        goal: bool,
        hypotheses: Vec<Name>,
    },
    /// `split` found no `if` or `match` in the goal that it could split.
    SplitGoal {
        hint: Option<&'static str>,
        trace_failure: bool,
    },
    /// `split at h` found none in the type of `h`.
    SplitHypothesis {
        local: Name,
        hint: Option<&'static str>,
        trace_failure: bool,
    },
    /// `split at *` found none in the goal or in the hypotheses it tries.
    SplitWildcard {
        hypotheses: Vec<Name>,
        trace_failure: bool,
    },
    /// `split at h` naming no local.
    SplitUnknownHypothesis(Name),
    /// The first candidate is a `match`, which the pin splits with its matcher's splitter
    /// (vendored src/Lean/Meta/Tactic/Split.lean). Not implemented here, and never caught by
    /// `first`/`try`: the pin's `split` succeeds there.
    SplitMatchUnsupported,
    /// A decided conditional whose dictionary or `Bool` reads a variable bound inside the
    /// goal: the pin's `simp` reduces it, this engine's reduction cannot abstract it. Never
    /// caught, as above.
    SplitBoundDecision,
    /// A conditional whose condition a reduction rewrites, but whose dictionary (or a branch
    /// binding its evidence) does not mention what changed: the pin's `ite_congr`/`dite_congr`
    /// synthesize a new dictionary and cast the branches, which this engine's reduction does
    /// not. Never caught, as above.
    SplitDependentCondition,
    RewriteLocation,
    RewriteMetavariablePattern,
    SimplificationNoProgress,
    DefinitionalSimplificationNoProgress,
    SimplificationCycle,
    EliminationLocal,
    EliminationCoverage,
    EliminationArity,
    /// `induction` on a major whose type has an index that is not a local
    /// variable: the pin's `checkInductionTargets` (vendored
    /// Lean/Elab/Tactic/Induction.lean:947-954) refuses it and suggests `cases`.
    InductionIndexNotVariable,
    /// `induction` on a major whose type repeats one index local.
    InductionIndexRepeated,
    /// `induction` on a major whose parameters mention one of its index
    /// locals: the pin's motive, abstracted over the index, cannot be typed.
    InductionMotiveMismatch,
    UnsupportedEliminator,
    InvalidGeneralization,
    SubstitutionLocal,
    /// `subst h` on `h : HEq a b` whose two types are not definitionally equal. The pin's
    /// `subst` (vendored src/Lean/Meta/Tactic/Subst.lean) turns an `HEq` into an `Eq` only
    /// when they are (`heqToEq`); otherwise it reads `h` as a variable to eliminate and finds
    /// no equation for it.
    SubstitutionNoEquation {
        local: Name,
    },
    /// `injection h with …` gave more names than it made equations. The pin's `noConfusion`
    /// makes none for a proof field, so those take no name (`checkUnusedIds`, vendored
    /// src/Lean/Elab/Tactic/Injection.lean).
    InjectionUnusedNames {
        unused: Vec<Name>,
    },
    /// `injections` nested five injections (`Meta.injections`' `maxDepth`): the pin's
    /// "recursion depth exceeded", which undoes the injection whose continuation reached it.
    InjectionsDepth,
    /// `rename_i` named more hypotheses than are inaccessible or shadowed
    /// (`renameInaccessibles`, vendored src/Lean/Elab/Tactic/RenameInaccessibles.lean).
    RenameTooManyNames,
    /// `rename e => h` found no hypothesis whose type unifies with `e` (`evalRename`).
    RenameNoHypothesis,
    /// `clear` of a local that a later local, or the target, still reads (`MVarId.clear`,
    /// vendored src/Lean/Meta/Tactic/Clear.lean); `dependent: None` is the target.
    ClearDependency {
        local: Name,
        dependent: Option<Name>,
    },
    ClearNamedPatternEquality,
    /// `specialize e` whose head is not a local hypothesis (`evalSpecialize`, vendored
    /// src/Lean/Elab/Tactic/ElabTerm.lean).
    SpecializeRequiresLocal,
    /// `case t => …` with no goal tagged `t` (`getCaseGoals`, vendored
    /// src/Lean/Elab/Tactic/BuiltinTactic.lean).
    CaseTagNotFound(Name),
    /// Every original goal rejected `any_goals`' body, including an empty frontier.
    AnyGoalsFailed,
    /// `repeat1'` made no progress on any goal (`Lean.Meta.repeat1'`, vendored
    /// src/Lean/Meta/Tactic/Repeat.lean:68).
    Repeat1PrimeFailed,
    /// A conv tactic on a goal that is not an equation (the pin's "Internal error:
    /// Conversion-mode tactic found an invalid `conv` goal", vendored
    /// src/Lean/Elab/Tactic/Conv/Basic.lean).
    ConvInvalidGoal,
    /// `conv`'s end left goals that reflexivity and instance synthesis do not close
    /// (`convert`, vendored src/Lean/Elab/Tactic/Conv/Basic.lean).
    ConvUnsolvedGoals {
        count: usize,
    },
    /// A conv tactic's own failure, in the pin's words (`arg`, `congr`, `ext`, `pattern`, …,
    /// vendored src/Lean/Elab/Tactic/Conv/*.lean), without the expressions it appends.
    ConvFailure(String),
    /// A conv-mode case this engine does not build, named. Never caught by `first`/`try`: the
    /// pin may succeed there.
    ConvUnsupported(&'static str),
    ConstructorEquality,
    NoContradiction,
    ArithmeticUnsupported,
    ArithmeticNoContradiction,
    ArithmeticInvalidCertificate,
    /// `simp?`, `simp_all?` or `dsimp?` whose run this engine performed, but whose
    /// suggestion it cannot reproduce exactly: the pin's `simp only` call depends on the
    /// order the pin's simplifier visits terms and selects rules, which is modeled here only
    /// for the named fragment. Never caught by `first`/`try`: the pin's tactic succeeds.
    SimpSuggestionUnsupported(&'static str),
    /// `trace.Meta.Tactic.simp.*` on a simplification outside the exact fragment this engine
    /// reproduces. Never caught by `first`/`try`: reported as a typed capability boundary (exit 5).
    SimpTraceUnsupported(&'static str),
    /// A named simp set requires an execution phase this engine does not yet
    /// reproduce. Never caught by `first`/`try`: the pin may succeed there.
    SimpSetUnsupported(&'static str),
    /// A simplification procedure's case this engine does not reproduce (`Nat.reducePow`'s
    /// warning above `exponentiation.threshold`, a decision without a `Decidable` instance).
    /// Never caught by `first`/`try`: the pin does something else there.
    SimprocUnsupported(&'static str),
}
impl std::fmt::Display for TacticError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::ExplicitFailure => write!(f, "explicit tactic failure"),
            Self::FailedWith(message) => f.write_str(message),
            Self::SimpSuggestionUnsupported(reason) => write!(
                f,
                "simp suggestion outside the fragment this engine reproduces: {reason}"
            ),
            Self::SimpTraceUnsupported(reason) => write!(
                f,
                "simp trace outside the fragment this engine reproduces: {reason}"
            ),
            Self::SimpSetUnsupported(reason) => write!(
                f,
                "named simp set outside what this engine reproduces: {reason}"
            ),
            Self::SimprocUnsupported(reason) => write!(
                f,
                "simplification procedure outside what this engine reproduces: {reason}"
            ),
            Self::UnsupportedTactic(kind) => {
                write!(f, "unsupported tactic `{}`", kind.to_display_string())
            }
            Self::AuxLemmaUnsupported(reason) => {
                write!(f, "as_aux_lemma does not yet support {reason}")
            }
            Self::FailIfSuccessSucceeded => write!(
                f,
                "the tactic provided to `fail_if_success` succeeded but was expected to fail"
            ),
            Self::GuardTargetMismatch => write!(
                f,
                "guard_target: the main goal is not what it was expected to be"
            ),
            Self::GuardExprMismatch => write!(
                f,
                "guard_expr: the two terms do not match by the given relation"
            ),
            Self::GuardHypExpectedLocal => {
                write!(f, "guard_hyp: expected a local hypothesis")
            }
            Self::GuardHypTypeMismatch(name) => write!(
                f,
                "guard_hyp: hypothesis `{}` has a different type",
                name.to_display_string()
            ),
            Self::GuardHypValueMismatch(name) => write!(
                f,
                "guard_hyp: hypothesis `{}` has a different value",
                name.to_display_string()
            ),
            Self::GuardHypNotLet(name) => {
                write!(f, "`{}` is not a let binding", name.to_display_string())
            }
            Self::GuardHypMissingValue(name) => {
                write!(f, "`{}` is a let binding", name.to_display_string())
            }
            Self::ExpectedGoal => write!(f, "by proof requires an expected type"),
            Self::ExpectedProposition => write!(f, "decision requires a proposition"),
            Self::InvalidSimpTheorem => {
                write!(f, "Invalid simp theorem: Expected a proposition")
            }
            Self::InvalidGrindParameter(message) => f.write_str(message),
            Self::GrindFailed => f.write_str("`grind` failed"),
            Self::ReverseSimpExtension => {
                write!(
                    f,
                    "Invalid `←` modifier: Cannot be used on a simp extension"
                )
            }
            Self::ReverseSimproc(name) => write!(
                f,
                "Invalid `←` modifier: `{}` is a simproc",
                name.to_display_string()
            ),
            Self::DecisionNotTrue => write!(f, "decision did not reduce to a proof of the goal"),
            Self::DecideConflictingModes { native_tactic } => {
                let tactic = if *native_tactic {
                    "native_decide"
                } else {
                    "decide"
                };
                write!(
                    f,
                    "Tactic `{tactic}` failed: Cannot simultaneously set both `+kernel` and `+native`"
                )
            }
            // The pin's words, without the proposition and the hint it prints after them.
            Self::DecideFreeVariables { .. } => {
                write!(f, "Expected type must not contain free variables")
            }
            // The pin's words, without the proposition it prints between them.
            Self::NativeDecideFalse { tactic, .. } => write!(
                f,
                "Tactic `{}` evaluated that the proposition is false",
                tactic.to_display_string()
            ),
            Self::NativeDecideNoncomputable {
                tactic, dependency, ..
            } => write!(
                f,
                "Tactic `{}` failed. Error: {}",
                tactic.to_display_string(),
                SourceInferenceError::NoncomputableDependency(dependency.clone())
            ),
            Self::DecideFalse { .. } => {
                write!(f, "Tactic `decide` proved that the proposition is false")
            }
            Self::NativeDecideOpen {
                tactic,
                metavariables,
                ..
            } => write!(
                f,
                "Tactic `{}` failed: Cannot native decide proposition with {}",
                tactic.to_display_string(),
                if *metavariables {
                    "metavariables"
                } else {
                    "free variables"
                }
            ),
            Self::NoGoals { .. } => write!(f, "tactic has no remaining goal"),
            Self::UnsolvedGoals { count } => write!(f, "proof script left {count} unsolved goals"),
            Self::SyntheticHoleOutsideRefine => write!(f, "synthetic proof holes require refine"),
            Self::UnassignedNaturalHole => {
                write!(f, "refine left a placeholder it could not synthesize")
            }
            Self::IncompatibleSyntheticHole => {
                write!(f, "named synthetic hole used at incompatible type or scope")
            }
            Self::NoConstructor => write!(f, "no constructor applies to the current goal"),
            Self::ExpectedTwoConstructors => write!(
                f,
                "left/right require an inductive type with two constructors"
            ),
            Self::NoMatchingAssumption => write!(f, "no local assumption matches the goal"),
            Self::InvalidSearchArguments(reason) => write!(f, "solve_by_elim: {reason}"),
            Self::ApplyMismatch => write!(f, "apply conclusion does not match the goal"),
            Self::ChangeMismatch => {
                write!(f, "change target is not definitionally equal to the goal")
            }
            Self::ExpectedEquality => write!(f, "rewrite requires an instantiated equality proof"),
            Self::RewriteLocation => write!(
                f,
                "rewrite location must name an available local hypothesis"
            ),
            Self::RewriteNoMatch => write!(f, "rewrite found no matching occurrence in the goal"),
            Self::RewriteMotive => write!(f, "motive is not type correct"),
            Self::RewriteEquations { declaration, hint } => {
                write!(
                    f,
                    "Failed to rewrite using equation theorems for `{}`",
                    declaration.to_display_string()
                )?;
                if *hint {
                    write!(
                        f,
                        "\n\nHint: Try rewriting with `{}`",
                        Name::str(declaration.clone(), "eq_def").to_display_string()
                    )?;
                }
                Ok(())
            }
            Self::UnfoldFailed(name) => write!(
                f,
                "unfold failed for `{}` in the selected location",
                name.to_display_string()
            ),
            // The pin's words, without the goal it appends.
            Self::DeltaFailed { declarations, at } => {
                write!(
                    f,
                    "Tactic `delta` failed: did not delta reduce [{}]",
                    declarations
                        .iter()
                        .map(Name::to_display_string)
                        .collect::<Vec<_>>()
                        .join(", ")
                )?;
                if let Some(at) = at {
                    write!(f, " at {}", at.to_display_string())?;
                }
                Ok(())
            }
            Self::UnfoldStuckMatch(name) => write!(
                f,
                "unfold of `{}` where its match does not reduce, which the pin shows as a `match`",
                name.to_display_string()
            ),
            // The pin's words (vendored src/Lean/Elab/Tactic/Split.lean), without the goal it
            // appends, and naming a hypothesis rather than printing its type.
            Self::SplitTermUnsupported { local } => {
                write!(
                    f,
                    "Tactic `split` failed: Specifying a term to split is not supported yet"
                )?;
                if let Some(local) = local {
                    let local = local.to_display_string();
                    write!(
                        f,
                        "\n\nHint: To apply `split` at the hypothesis `{local}`, use `split at {local}`:\n  split a\u{332}t\u{332} \u{332}{local}"
                    )?;
                }
                Ok(())
            }
            Self::SplitMultipleLocations { goal, hypotheses } => {
                let names: Vec<String> = hypotheses
                    .iter()
                    .map(|name| format!("`{}`", name.to_display_string()))
                    .collect();
                // `MessageData.andList`, after a word the pin joins without a space.
                let list = match names.as_slice() {
                    [] => String::new(),
                    [one] => one.clone(),
                    [first, second] => format!("{first} and {second}"),
                    [init @ .., last] => format!("{}, and {last}", init.join(", ")),
                };
                write!(
                    f,
                    "Tactic `split` failed: Specifying multiple targets ({}{}{list}) is not supported\n\nHint: Specify a single target to split, or use `split at *` to split the first target that can be automatically split",
                    if *goal { "the goal and " } else { "" },
                    if hypotheses.len() == 1 {
                        "hypothesis"
                    } else {
                        "hypotheses"
                    }
                )
            }
            Self::SplitGoal {
                hint,
                trace_failure,
            } => {
                write!(
                    f,
                    "Tactic `split` failed: Could not split an `if` or `match` expression in the goal"
                )?;
                write_split_hints(f, *hint, !*trace_failure)
            }
            Self::SplitHypothesis {
                local,
                hint,
                trace_failure,
            } => {
                write!(
                    f,
                    "Tactic `split` failed: Could not split an `if` or `match` expression in the type of `{}`",
                    local.to_display_string()
                )?;
                write_split_hints(f, *hint, !*trace_failure)
            }
            Self::SplitWildcard {
                hypotheses,
                trace_failure,
            } => {
                if hypotheses.is_empty() {
                    write!(
                        f,
                        "Tactic `split` failed: Could not split the goal, and no hypotheses that could be automatically split were found"
                    )?;
                } else {
                    let names: Vec<String> = hypotheses
                        .iter()
                        .map(|name| format!("`{}`", name.to_display_string()))
                        .collect();
                    write!(
                        f,
                        "Tactic `split` failed: Could not split the goal or any of the following hypotheses: {}",
                        names.join(", ")
                    )?;
                }
                write!(
                    f,
                    "\n\nNote: `split at *` does not attempt to split at non-propositional hypotheses or those on which other hypotheses depend. It may still be possible to manually split a hypothesis using `split at`"
                )?;
                write_split_hints(f, None, !*trace_failure)
            }
            Self::SplitUnknownHypothesis(name) => {
                write!(f, "Unknown identifier `{}`", name.to_display_string())
            }
            Self::SplitMatchUnsupported => write!(
                f,
                "split on a `match` expression is not implemented: the pin splits it with the matcher's splitter"
            ),
            Self::SplitBoundDecision => write!(
                f,
                "split cannot reduce a conditional whose decision reads a variable bound in the goal"
            ),
            Self::SplitDependentCondition => write!(
                f,
                "split cannot reduce a conditional inside the condition of another whose decision does not mention it"
            ),
            Self::RewriteMetavariablePattern => {
                write!(f, "rewrite pattern has an unresolved metavariable head")
            }
            Self::DefinitionalSimplificationNoProgress => {
                write!(f, "`dsimp` made no progress")
            }
            Self::SimplificationNoProgress => write!(f, "simp only made no progress"),
            Self::SimplificationCycle => write!(f, "simp only encountered a rewrite cycle"),
            Self::EliminationLocal => write!(f, "elimination requires a local variable"),
            Self::EliminationCoverage => write!(
                f,
                "elimination alternatives must cover each constructor exactly once"
            ),
            Self::EliminationArity => {
                write!(f, "elimination has duplicate or excessive binder names")
            }
            Self::InductionIndexNotVariable => write!(
                f,
                "Invalid target: Index in target's type is not a variable (consider using the `cases` tactic instead)"
            ),
            Self::InductionIndexRepeated => write!(
                f,
                "Invalid target: Target (or one of its indices) occurs more than once"
            ),
            Self::InductionMotiveMismatch => write!(f, "Type mismatch when assigning motive"),
            Self::UnsupportedEliminator => write!(
                f,
                "elimination requires a supported admitted single-family recursor"
            ),
            Self::InvalidGeneralization => {
                write!(f, "invalid or dependent elimination generalization")
            }
            Self::SubstitutionLocal => {
                write!(f, "subst requires an acyclic local-variable equality")
            }
            // The pin's words.
            Self::InjectionUnusedNames { unused } => write!(
                f,
                "Tactic `injection` failed: too many identifiers provided, unused: [{}]",
                unused
                    .iter()
                    .map(Name::to_display_string)
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
            Self::InjectionsDepth => {
                write!(f, "Tactic `injections` failed: recursion depth exceeded")
            }
            // The pin's words.
            Self::SubstitutionNoEquation { local } => write!(
                f,
                "Tactic `subst` failed: did not find equation for eliminating '{}'",
                local.to_display_string()
            ),
            // The pin's words.
            Self::RenameTooManyNames => write!(f, "too many variable names provided"),
            // The pin's words, without the type it prints after them.
            Self::RenameNoHypothesis => write!(f, "Failed to find a hypothesis with type"),
            Self::ClearNamedPatternEquality => {
                f.write_str("clearing a named pattern binder requires its equality witness")
            }
            Self::ClearDependency {
                local,
                dependent: Some(dependent),
            } => write!(
                f,
                "Tactic `clear` failed: variable '{}' depends on '{}'",
                dependent.to_display_string(),
                local.to_display_string()
            ),
            Self::ClearDependency {
                local,
                dependent: None,
            } => write!(
                f,
                "Tactic `clear` failed: target depends on '{}'",
                local.to_display_string()
            ),
            Self::CaseTagNotFound(tag) => {
                write!(f, "Case tag `{}` not found.", tag.to_display_string())
            }
            Self::AnyGoalsFailed => write!(f, "Tactic failed on all goals"),
            Self::Repeat1PrimeFailed => write!(f, "`repeat1'` made no progress"),
            Self::SpecializeRequiresLocal => write!(
                f,
                "'specialize' requires a term of the form `h x_1 .. x_n` where `h` appears in the local context"
            ),
            Self::ConvInvalidGoal => write!(
                f,
                "Internal error: Conversion-mode tactic found an invalid `conv` goal"
            ),
            // The pin's words, without the goals it lists after them.
            Self::ConvUnsolvedGoals { .. } => {
                write!(f, "Tactic `conv` failed: There are unsolved goals")
            }
            Self::ConvFailure(message) => write!(f, "{message}"),
            Self::ConvUnsupported(what) => {
                write!(f, "conv mode does not support {what} here")
            }
            Self::ConstructorEquality => write!(
                f,
                "constructor equality has no supported injective fields or contradiction"
            ),
            Self::NoContradiction => write!(f, "no supported contradictory evidence was found"),
            Self::ArithmeticUnsupported => write!(
                f,
                "omega requires its native provider and checked Init.Omega declarations"
            ),
            Self::ArithmeticNoContradiction => write!(f, "omega could not prove the goal"),
            Self::ArithmeticInvalidCertificate => {
                write!(f, "native arithmetic returned an invalid certificate")
            }
            Self::MalformedScript => write!(f, "unsupported or malformed native proof script"),
        }
    }
}
fn error(reason: TacticError) -> NatDefinitionElabError {
    failure(SourceInferenceError::Tactic(reason))
}

fn no_goals(instruction: Option<&Syntax>) -> NatDefinitionElabError {
    error(TacticError::NoGoals {
        offset: instruction
            .and_then(deprecated::syntax_span)
            .map(|(start, _)| BytePos(start)),
    })
}

/// The hints the pin's `split` adds to a failure (vendored src/Lean/Elab/Tactic/Split.lean):
/// `mkCasesHint` for a conjunction, pair or structure, then the `trace.split.failure` hint.
fn write_split_hints(
    f: &mut std::fmt::Formatter<'_>,
    hint: Option<&'static str>,
    show_trace_hint: bool,
) -> std::fmt::Result {
    if let Some(kind) = hint {
        write!(
            f,
            "\n\nHint: If you meant to destruct this {kind}, use the `cases` tactic instead"
        )?;
    }
    if show_trace_hint {
        write!(
            f,
            "\n\nHint: Use `set_option trace.split.failure true` to display additional diagnostic information"
        )?;
    }
    Ok(())
}

/// Application callers select the order of their *real* pending obligations.
/// Manual tactics prefer nondependent goals; search's constructor discharger
/// follows the original telescope, so a witness choice can be backtracked.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum ApplyGoalOrder {
    NonDependentFirst,
    Telescope,
}

#[derive(Clone)]
pub(super) struct ProofGoal {
    pub(in crate::source) id: MVarId,
    pub(super) target: Expr,
    pub(super) lctx: LocalContext,
    pub(in crate::source) introduced: Vec<LocalDecl>,
    /// The goal's type carries the pin's `noImplicitLambda` annotation: it is the `?_` of a
    /// `refine no_implicit_lambda% …` (`have`, `let`, `suffices`, `let rec`, `match`), so
    /// `exact` and `refine` elaborate their term against it without the implicit lambda.
    pub(in crate::source) no_implicit_lambda: bool,
}
#[derive(Clone)]
enum Work<'a> {
    EndAttempt(usize),
    EndControl(usize),
    EndOptions(Box<OptionScope<'a>>),
    Rewrite(ProofGoal, std::collections::VecDeque<RewriteRule<'a>>, bool),
    Goal(ProofGoal),
    Close(ProofGoal, Expr),
    Script(ProofGoal, Vec<&'a Syntax>),
    EliminationPreTactic(ProofGoal, eliminate::PreTactic<'a>),
    Term(ProofGoal, &'a Syntax, Option<matching::SourceBranchTyping>),
    NestedAnonymous(ProofGoal, FVarId, matching::NestedAnonymous<'a>, bool),
    EndScript(Vec<&'a Syntax>, usize),
}
#[derive(Clone)]
// The lexical barrier restores options, tactic-local instances and the ambient transparency.
struct OptionScope<'a> {
    options: KVMap,
    instance_scopes: crate::instances::scoped::ActiveScopes,
    source_scope: Option<(OnWrite<SourceScope>, usize)>,
    transparency: Option<UnificationTransparency>,
    instructions: Vec<&'a Syntax>,
    cursor: usize,
}
#[derive(Clone)]
pub(super) struct ProofState<'a> {
    extent: Option<Box<std::ops::Range<usize>>>,
    saved: LocalContext,
    target: Expr,
    root: Expr,
    instructions: Vec<&'a Syntax>,
    cursor: usize,
    work: Vec<Work<'a>>,
    controls: Vec<control::Frame<'a>>,
    owned_frame: Option<imported_macros::OwnedFrame<'a>>,
}
/// A local a tactic adds: a hypothesis (`have`) or a definition with its value (`let`).
/// `replaces` is the hypothesis `replace` supersedes, cleared once the new one is in place
/// unless something still reads it.
#[derive(Clone)]
pub(super) struct LocalBinding {
    pub(super) name: Name,
    pub(super) opaque: bool,
    pub(super) replaces: Option<FVarId>,
}

/// Whether a tactic `have`/`let`/`replace` declaration requires the full term
/// elaborator (`refine_lift have/let $c $d; ?_`, vendored src/Init/Tactics.lean:942,980):
/// patterns (`letPatDecl`), equations (`letEqnsDecl`), or `letIdDecl` with binders.
fn needs_refine_lift_local_decl(declaration: &Syntax) -> bool {
    let Syntax::Node { kind, args, .. } = declaration else {
        return false;
    };
    if kind != &parser_kind(&["Term", "letDecl"]) {
        return false;
    }
    let [inner] = args.as_slice() else {
        return false;
    };
    let Syntax::Node {
        kind: inner_kind,
        args: inner_args,
        ..
    } = inner
    else {
        return false;
    };
    if inner_kind == &parser_kind(&["Term", "letPatDecl"])
        || inner_kind == &parser_kind(&["Term", "letEqnsDecl"])
    {
        return true;
    }
    if inner_kind == &parser_kind(&["Term", "letIdDecl"])
        && let Some(Syntax::Node {
            kind: binders_kind,
            args: binders,
            ..
        }) = inner_args.get(1)
    {
        return binders_kind == &Name::from_components(["null"]) && !binders.is_empty();
    }
    false
}

/// Extract the binding name from a `Term.letDecl` wrapping `letIdDecl` or `letEqnsDecl`,
/// so `replace` can clear the superseded hypothesis even when the declaration has binders.
fn local_declaration_name(declaration: &Syntax, opaque: bool) -> Option<Name> {
    let Syntax::Node { kind, args, .. } = declaration else {
        return None;
    };
    if kind != &parser_kind(&["Term", "letDecl"]) {
        return None;
    }
    let [
        Syntax::Node {
            kind: inner_kind,
            args: inner_args,
            ..
        },
    ] = args.as_slice()
    else {
        return None;
    };
    if inner_kind != &parser_kind(&["Term", "letIdDecl"])
        && inner_kind != &parser_kind(&["Term", "letEqnsDecl"])
    {
        return None;
    }
    let Syntax::Node {
        kind: id_kind,
        args: id_args,
        ..
    } = inner_args.first()?
    else {
        return None;
    };
    if id_kind != &parser_kind(&["Term", "letId"]) {
        return None;
    }
    match id_args.as_slice() {
        [Syntax::Node { kind, .. }]
            if opaque && kind == &Name::from_components(["hygieneInfo"]) =>
        {
            Some(Name::from_components(["this"]))
        }
        [Syntax::Ident { val, .. }] if !val.is_anonymous() && val.parent().is_anonymous() => {
            Some(val.clone())
        }
        _ => None,
    }
}

/// A `have`/`let`/`replace` declaration's single `letIdDecl`, with no binders: its name
/// (`this` for an anonymous `have`, none for `_`), its optional type and its value.
pub(super) fn local_declaration(
    declaration: &Syntax,
    opaque: bool,
) -> Result<(Option<Name>, Option<&Syntax>, &Syntax), NatDefinitionElabError> {
    let [declaration] = expect_node(
        declaration,
        &parser_kind(&["Term", "letDecl"]),
        1,
        "local tactic declaration",
    )?
    else {
        return Err(error(TacticError::MalformedScript));
    };
    let [id, binders, annotation, assign, value] = expect_node(
        declaration,
        &parser_kind(&["Term", "letIdDecl"]),
        5,
        "local tactic declaration",
    )?
    else {
        return Err(error(TacticError::MalformedScript));
    };
    expect_empty_null(binders, "local tactic without binders")?;
    expect_atom(assign, ":=", "local tactic assignment")?;
    let [id] = expect_node(id, &parser_kind(&["Term", "letId"]), 1, "local tactic name")? else {
        return Err(error(TacticError::MalformedScript));
    };
    let name = match id {
        Syntax::Node { kind, .. } if opaque && kind == &Name::from_components(["hygieneInfo"]) => {
            Some(Name::from_components(["this"]))
        }
        Syntax::Node { kind, .. } if kind == &parser_kind(&["Term", "hole"]) => None,
        Syntax::Ident { val, .. } if !val.is_anonymous() && val.parent().is_anonymous() => {
            Some(val.clone())
        }
        _ => return Err(error(TacticError::MalformedScript)),
    };
    Ok((name, optional_type_syntax(annotation)?, value))
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(in crate::source) enum RewriteOccs {
    #[default]
    All,
    Pos(Vec<usize>),
    Neg(Vec<usize>),
}

impl RewriteOccs {
    pub(super) fn is_all(&self) -> bool {
        matches!(self, Self::All)
    }

    pub(super) fn contains(&self, occurrence: usize) -> bool {
        match self {
            Self::All => true,
            Self::Pos(indices) => indices.contains(&occurrence),
            Self::Neg(indices) => !indices.contains(&occurrence),
        }
    }
}

#[derive(Clone)]
pub(super) struct RewriteRule<'a> {
    pub(super) syntax: &'a Syntax,
    pub(super) reverse: bool,
    /// Simp's theorem phase; ordinary `rw` ignores this field.
    pub(super) post: bool,
    /// The global declaration a bare identifier selects (`resolveSimpIdTheorem?`), for a simp
    /// rule whose call holds a permutation rule; it is then keyed as the pin's discrimination
    /// tree keys that theorem (`simp_rules_keyed`).
    pub(super) global: Option<Name>,
    /// Occurrence selector from `rw (occs := ...)`; simp rules always use `All`.
    pub(super) occs: RewriteOccs,
    /// Pre-elaborated closed term and discrimination keys for compound explicit
    /// `simp` term rules (such as `filter_some_neg h`), matching `elabSimpArgs`.
    pub(super) preelaborated: Option<std::sync::Arc<rewrite::PreelaboratedSimpRule>>,
}

pub(super) enum ProofAction<'a> {
    AuxLemma {
        goal: ProofGoal,
        body: &'a Syntax,
    },
    Change {
        goal: ProofGoal,
        target: &'a Syntax,
        locations: Option<rewrite::RewriteLocations>,
    },
    Simpa {
        goal: ProofGoal,
        args: &'a [Syntax],
        using: &'a Syntax,
    },
    Eliminate {
        goal: ProofGoal,
        args: &'a [Syntax],
        induction: bool,
        targets: Vec<(Option<Name>, &'a Syntax)>,
    },
    Generalize {
        goal: ProofGoal,
        arguments: Vec<(Name, Option<Name>, &'a Syntax)>,
        hypotheses: Vec<FVarId>,
    },
    Cases {
        goal: ProofGoal,
        name: Name,
        proposition: &'a Syntax,
        branches: Option<(&'a Syntax, &'a Syntax)>,
    },
    Attempt(backtrack::Spec<'a>),
    AttemptComplete(usize),
    /// `refine e`, or `refine' e` (`placeholders`), whose `_`s are new goals too.
    Refine {
        syntax: &'a Syntax,
        goal: ProofGoal,
        placeholders: bool,
    },
    Binding {
        goal: ProofGoal,
        binding: LocalBinding,
        annotation: Option<&'a Syntax>,
        value: &'a Syntax,
    },
    /// `specialize e`: `e` is elaborated, then replaces its head hypothesis in place.
    Specialize {
        goal: ProofGoal,
        term: &'a Syntax,
    },
    Rewrite {
        goal: ProofGoal,
        rule: RewriteRule<'a>,
        remaining: std::collections::VecDeque<RewriteRule<'a>>,
        close: bool,
    },
    Term {
        syntax: &'a Syntax,
        goal: ProofGoal,
        apply: bool,
    },
    /// A term branch belongs to its enclosing term's refinement, rather than
    /// introducing the independent hole-closure obligation of `exact`.
    MatchTerm {
        syntax: &'a Syntax,
        goal: ProofGoal,
        source: Option<matching::SourceBranchTyping>,
    },
    Complete(Typed),
    OwnedComplete(imported_macros::TacticCompletion),
}

impl Context {
    pub(super) fn proof_goal(
        &mut self,
        target: Expr,
    ) -> Result<(Expr, ProofGoal), NatDefinitionElabError> {
        let hole = self.hole(target.clone())?;
        let ExprNode::MVar { id } = hole.node() else {
            unreachable!("fresh hole");
        };
        let goal = ProofGoal {
            id: id.clone(),
            no_implicit_lambda: self.implicit_lambda_blocked(&target)?,
            target,
            lctx: self.txn.lctx.clone(),
            introduced: Vec::new(),
        };
        Ok((hole, goal))
    }

    pub(super) fn split_decision_goal_with_branches<'a>(
        &mut self,
        proof: &mut ProofState<'a>,
        goal: ProofGoal,
        name: Name,
        proposition: Typed,
        branches: Option<(&'a Syntax, &'a Syntax)>,
    ) -> Result<(), NatDefinitionElabError> {
        self.split_decision_goal(proof, goal, name, proposition)?;
        if let Some((yes_seq, no_seq)) = branches {
            let Some(Work::Goal(yes_goal)) = proof.work.pop() else {
                return Err(error(TacticError::MalformedScript));
            };
            let Some(Work::Goal(no_goal)) = proof.work.pop() else {
                return Err(error(TacticError::MalformedScript));
            };
            self.start_goal_control(proof, no_goal, no_seq, control::Mode::Solve)?;
            self.start_goal_control(proof, yes_goal, yes_seq, control::Mode::Solve)?;
        }
        Ok(())
    }

    pub(super) fn start_proof<'a>(
        &mut self,
        syntax: &'a Syntax,
        expected: Option<Expr>,
    ) -> Result<ProofState<'a>, NatDefinitionElabError> {
        let mut target = expected.ok_or_else(|| error(TacticError::ExpectedGoal))?;
        // The pin runs a tactic block only after `synthesizeSyntheticMVars` has
        // applied default instances, so `have h : 0 = 0 := by rfl` sees `(0 : Nat)`.
        // This engine starts the block where it is visited, so default the
        // pending instance goals first when the goal is still open.
        if target.has_expr_mvar() {
            self.resolve_instances_with_defaults()?;
            target = self.instantiate(&target)?;
        }
        let kind = if syntax.kind() == Some(&parser_kind(&["Term", "byTactic'"])) {
            parser_kind(&["Term", "byTactic'"])
        } else {
            parser_kind(&["Term", "byTactic"])
        };
        let parts = expect_node(syntax, &kind, 2, "by proof")?;
        expect_atom(&parts[0], "by", "by keyword")?;
        let instructions = self.proof_instructions(&parts[1])?;
        let (root, goal) = self.proof_goal(target.clone())?;
        let extent = self.observation_extent(syntax)?.map(Box::new);
        self.observe_by(&parts[0], &goal)?;
        Ok(ProofState {
            extent,
            saved: self.txn.lctx.clone(),
            target,
            root,
            instructions,
            cursor: 0,
            work: vec![Work::Goal(goal)],
            controls: Vec::new(),
            owned_frame: None,
        })
    }

    /// A single user script handles all recursive-call obligations, in source
    /// order, just as the pin's `solveDecreasingGoals` does. Reusing the normal
    /// proof driver preserves tactic controls, alternatives, and resource rules.
    pub(super) fn start_decreasing_proof<'a>(
        &mut self,
        syntax: &'a Syntax,
        goals: Vec<ProofGoal>,
    ) -> Result<ProofState<'a>, NatDefinitionElabError> {
        let first = goals
            .first()
            .ok_or_else(|| error(TacticError::ExpectedGoal))?;
        Ok(ProofState {
            extent: self.observation_extent(syntax)?.map(Box::new),
            saved: self.txn.lctx.clone(),
            target: first.target.clone(),
            root: Expr::mvar(first.id.clone()),
            instructions: self.proof_instructions(syntax)?,
            cursor: 0,
            work: goals.into_iter().rev().map(Work::Goal).collect(),
            controls: Vec::new(),
            owned_frame: None,
        })
    }

    fn proof_instructions<'a>(
        &mut self,
        syntax: &'a Syntax,
    ) -> Result<Vec<&'a Syntax>, NatDefinitionElabError> {
        let mut instructions = Vec::new();
        let mut pending = vec![(syntax, true)];
        while let Some((syntax, sequence)) = pending.pop() {
            self.tick()?;
            if !sequence {
                if let Syntax::Node { kind, args, .. } = syntax
                    && kind == &parser_kind(&["Tactic", "paren"])
                {
                    let [open, body, close] = args.as_slice() else {
                        return Err(error(TacticError::MalformedScript));
                    };
                    expect_atom(open, "(", "tactic sequence opening")?;
                    expect_atom(close, ")", "tactic sequence closing")?;
                    pending.push((body, true));
                } else {
                    instructions.push(syntax);
                }
                continue;
            }
            // `{ tacs }` (`tacticSeqBracketed := "{" sepByIndent tactic "; " "}"`) is the body of
            // its own focus here; as a sequence, it is that one focused instruction.
            let rows = if let Syntax::Node { kind, args, .. } = syntax
                && kind == &parser_kind(&["Tactic", "tacticSeqBracketed"])
            {
                let [open, rows, close] = args.as_slice() else {
                    return Err(error(TacticError::MalformedScript));
                };
                expect_atom(open, "{", "bracketed tactic sequence opening")?;
                expect_atom(close, "}", "bracketed tactic sequence closing")?;
                rows
            } else {
                let sequence = expect_node(
                    syntax,
                    &parser_kind(&["Tactic", "tacticSeq"]),
                    1,
                    "tactic sequence",
                )?;
                if sequence[0].kind() == Some(&parser_kind(&["Tactic", "tacticSeqBracketed"])) {
                    pending.push((&sequence[0], false));
                    continue;
                }
                &expect_node(
                    &sequence[0],
                    &parser_kind(&["Tactic", "tacticSeq1Indented"]),
                    1,
                    "flat tactic sequence",
                )?[0]
            };
            let rows = expect_null_args(rows, "tactic sequence rows")?;
            for (index, row) in rows.iter().enumerate().rev() {
                self.tick()?;
                if index % 2 == 0 {
                    pending.push((row, false));
                } else if !matches!(row, Syntax::Atom { val, .. } if val == ";") {
                    // Otherwise a line break, which the pin's `sepByIndent` records as `[]`.
                    expect_empty_null(row, "tactic separator")
                        .map_err(|_| error(TacticError::MalformedScript))?;
                }
            }
        }
        Ok(instructions)
    }

    /// A tactic is syntax its declaring module adds, as a `ParserDescr` constant named after its
    /// kind (`Lean.Parser.Tactic.guardTarget`, from `Init/Guard.lean`). In a world built from
    /// Init's `.olean`s, which declare `Lean.ParserDescr`, a world whose imports do not reach that
    /// module lacks the constant, and the pin reads the tactic as unknown ("unknown tactic"). The
    /// seed declares no syntax and stands for the implicit Init, which declares every such tactic.
    pub(super) fn require_declared_tactic(
        &self,
        syntax_constant: &[&str],
    ) -> Result<(), NatDefinitionElabError> {
        let name = Name::from_components(syntax_constant.iter().copied());
        if self
            .txn
            .env
            .contains(&Name::from_components(["Lean", "ParserDescr"]))
            && !self.txn.env.contains(&name)
        {
            return Err(failure(SourceInferenceError::UnknownConstant(name)));
        }
        Ok(())
    }

    /// Try equality transactionally; a failed candidate retains no assignment.
    /// Inconclusive/resource/internal outcomes never mean "try another proof".
    pub(in crate::source) fn proof_types_match(
        &mut self,
        left: &Expr,
        right: &Expr,
    ) -> Result<bool, NatDefinitionElabError> {
        self.proof_types_match_with_budget(left, right, UnificationBudget::new(self.kernel))
    }

    /// Ambient (`Default`, or active tactic transparency scope) transactional
    /// definitional equality, matching the pin's `Meta.isDefEq` in `heqToEq`,
    /// `injection`, and `cases` index refinement (`Lean/Meta/Tactic/Subst.lean:122-138`).
    pub(in crate::source) fn proof_types_match_default(
        &mut self,
        left: &Expr,
        right: &Expr,
    ) -> Result<bool, NatDefinitionElabError> {
        let mut budget = UnificationBudget::new(self.kernel);
        budget.transparency = UnificationTransparency::Default;
        self.proof_types_match_with_budget(left, right, budget)
    }

    fn proof_types_match_with_budget(
        &mut self,
        left: &Expr,
        right: &Expr,
        budget: UnificationBudget,
    ) -> Result<bool, NatDefinitionElabError> {
        let budget = self.tactic_comparison_budget(budget);
        self.proof_types_match_at(left, right, budget)
    }

    /// Transparency scopes also govern the tactic's ordinary comparisons.
    fn tactic_comparison_budget(&self, mut budget: UnificationBudget) -> UnificationBudget {
        if self.tactic_transparency.is_some() {
            budget.transparency = self.ambient_transparency(budget.transparency);
            budget.offset_constraints = true;
        }
        budget
    }

    /// [`Self::proof_types_match_with_budget`] at exactly `budget`'s transparency, as a query
    /// that fixes its own does (`withTransparency`).
    fn proof_types_match_at(
        &mut self,
        left: &Expr,
        right: &Expr,
        budget: UnificationBudget,
    ) -> Result<bool, NatDefinitionElabError> {
        self.flush(false)?;
        self.unify_proof_types(left, right, budget)
    }

    /// The comparison of [`Self::proof_types_match_at`] alone, deciding now and leaving pending
    /// elaboration equations where they are.
    fn unify_proof_types(
        &mut self,
        left: &Expr,
        right: &Expr,
        mut budget: UnificationBudget,
    ) -> Result<bool, NatDefinitionElabError> {
        let strip_ascriptions = if let Some(config) = self.simp_reductions {
            config.configure(&mut budget);
            !config.zeta
        } else {
            false
        };
        let strip_aliases = !budget.zeta_delta && self.has_matrix_aliases();
        let stripped = if strip_ascriptions || strip_aliases {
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
            Some((left, right))
        } else {
            None
        };
        let (left, right) = stripped
            .as_ref()
            .map_or((left, right), |(left, right)| (left, right));
        // A `simpa using!` or `apply NeZero.out` comparison may fix the inputs
        // of a deferred `by` proof or an implicit class hole (`{inst : Zero R}`)
        // before that tactic/instance can run. Preserve its owner here just as
        // for source equations while keeping ground comparisons on the fast path.
        let has_mvars = left.has_expr_mvar() || right.has_expr_mvar();
        let result = if self.postponed_tactics.is_empty()
            && !(has_mvars
                && (self
                    .pending_synth_holes
                    .iter()
                    .any(|id| !self.txn.mvars.is_assigned(id))
                    || self
                        .instance_goals
                        .iter()
                        .any(|id| !self.txn.mvars.is_assigned(id))))
        {
            self.txn.unify(left, right, budget)
        } else {
            self.unify_pending(&[(left.clone(), right.clone())], budget)?
        };
        match result {
            Ok(report) => {
                assert!(report.awakened.is_empty(), "private source queue");
                Ok(true)
            }
            Err(UnificationError::Deferred(_) | UnificationError::NatOffsetMismatch) => Ok(false),
            Err(UnificationError::AssignmentCheck { outcome, .. })
                if matches!(*outcome, Outcome::Complete(Verdict::Rejected { .. })) =>
            {
                Ok(false)
            }
            Err(error) => Err(failure(SourceInferenceError::Unification(Box::new(error)))),
        }
    }

    /// The pin's `MVarId.assumptionCore`: the most recent hypothesis whose type matches the
    /// goal, as `assumption` uses it and as `injection` tries it on the goal it leaves.
    pub(super) fn matching_assumption(
        &mut self,
        goal: &ProofGoal,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        self.matching_assumption_except(goal, &std::collections::HashSet::new())
    }

    /// [`Self::matching_assumption`], never answering with a hypothesis in `hidden`.
    pub(super) fn matching_assumption_except(
        &mut self,
        goal: &ProofGoal,
        hidden: &std::collections::HashSet<FVarId>,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        self.matching_assumption_in_at(goal, hidden, true, UnificationTransparency::Default)
    }

    /// [`Self::matching_assumption`] at an explicit transparency (e.g. `omega`'s
    /// `Meta.withReducibleAndInstances (evalAssumption tk)` in `Omega/Frontend.lean:707`).
    pub(super) fn matching_assumption_with_transparency(
        &mut self,
        goal: &ProofGoal,
        transparency: UnificationTransparency,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        self.matching_assumption_in_at(goal, &std::collections::HashSet::new(), true, transparency)
    }

    /// The `assumption` tactic itself runs `MVarId.assumption` under
    /// `withAssignableSyntheticOpaque` (vendored `Lean/Elab/Tactic/BuiltinTactic.lean:288-292`,
    /// lean4#2361), so a hypothesis can assign a named hole such as `refine`'s `?w`. Tactics
    /// that call `assumptionCore` themselves, as `injection` does, keep the ordinary query.
    pub(super) fn assumption_tactic_match(
        &mut self,
        goal: &ProofGoal,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        let hidden = std::collections::HashSet::new();
        let sides =
            std::iter::once(&goal.target).chain(goal.lctx.decls().iter().map(|local| &local.type_));
        if !self.holds_synthetic_opaque(sides)? {
            return self.matching_assumption_in_at(
                goal,
                &hidden,
                true,
                UnificationTransparency::Default,
            );
        }
        // Pending elaboration equations are settled first and never run widened.
        self.flush(false)?;
        self.assigning_synthetic_opaque(|trial| {
            trial.matching_assumption_in_at(goal, &hidden, false, UnificationTransparency::Default)
        })
    }

    fn matching_assumption_in_at(
        &mut self,
        goal: &ProofGoal,
        hidden: &std::collections::HashSet<FVarId>,
        flush_first: bool,
        transparency: UnificationTransparency,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        if flush_first {
            self.flush(false)?;
        }
        let target = self.instantiate(&goal.target)?;
        let target_ground = !target.has_expr_mvar() && !target.has_level_mvar();
        let target_is_prop = target_ground
            && (self.expr_has_constant_prop_head(&target)
                || self.known_type(&target)?.is_some_and(
                    |sort| matches!(sort.node(), ExprNode::Sort { level } if level.is_always_zero()),
                ));
        let target_rigid_induct: Option<(Name, Option<Name>)> = {
            let mut t = &target;
            while let ExprNode::MData { expr, .. } = t.node() {
                t = expr;
            }
            let (thead, targs) = operators::spine(t);
            match thead.node() {
                ExprNode::Const { name, .. }
                    if matches!(
                        self.txn.env.find(name),
                        Some(fln_env::constants::ConstantInfo::Induct(_))
                    ) =>
                {
                    let eq_carrier = if *name == Name::from_components(["Eq"])
                        && let Some(alpha) = targs.first()
                    {
                        let mut a = alpha;
                        while let ExprNode::MData { expr, .. } = a.node() {
                            a = expr;
                        }
                        let (ahead, _) = operators::spine(a);
                        match ahead.node() {
                            ExprNode::Const { name: aname, .. }
                                if matches!(
                                    self.txn.env.find(aname),
                                    Some(fln_env::constants::ConstantInfo::Induct(_))
                                ) =>
                            {
                                Some(aname.clone())
                            }
                            _ => None,
                        }
                    } else {
                        None
                    };
                    Some((name.clone(), eq_carrier))
                }
                _ => None,
            }
        };
        let mut budget = UnificationBudget::new(self.kernel);
        budget.transparency = transparency;
        let budget = self.tactic_comparison_budget(budget);
        // The chosen fvar is observable in the proof term. Test each local
        // completely before an older exact match, even for propositions.
        for local in goal.lctx.decls().iter().rev() {
            self.tick()?;
            if self.is_matrix_hypothesis(local) || hidden.contains(&local.id) {
                continue;
            }
            if target_ground
                && !local.type_.has_expr_mvar()
                && !local.type_.has_level_mvar()
                && self.rewrite_same(&local.type_, &target)?
            {
                return Ok(Some(Expr::fvar(local.id.clone())));
            }
            if let Some((ref target_ind, ref target_eq_carrier)) = target_rigid_induct {
                let mut ltype = &local.type_;
                while let ExprNode::MData { expr, .. } = ltype.node() {
                    ltype = expr;
                }
                if matches!(
                    ltype.node(),
                    ExprNode::ForallE { .. } | ExprNode::Sort { .. }
                ) {
                    continue;
                }
                let (lhead, largs) = operators::spine(ltype);
                if let ExprNode::Const { name, .. } = lhead.node()
                    && matches!(
                        self.txn.env.find(name),
                        Some(fln_env::constants::ConstantInfo::Induct(_))
                    )
                {
                    if name != target_ind {
                        continue;
                    }
                    if let Some(target_carrier) = target_eq_carrier
                        && let Some(local_alpha) = largs.first()
                    {
                        let mut la = local_alpha;
                        while let ExprNode::MData { expr, .. } = la.node() {
                            la = expr;
                        }
                        let (la_head, _) = operators::spine(la);
                        if let ExprNode::Const { name: la_name, .. } = la_head.node()
                            && matches!(
                                self.txn.env.find(la_name),
                                Some(fln_env::constants::ConstantInfo::Induct(_))
                            )
                            && la_name != target_carrier
                        {
                            continue;
                        }
                    }
                }
            }
            if target_is_prop {
                let mut head = &local.type_;
                while let ExprNode::App { f, .. } | ExprNode::MData { expr: f, .. } = head.node() {
                    head = f;
                }
                let definitely_non_prop = match head.node() {
                    ExprNode::Sort { .. } => true,
                    ExprNode::Const { name, .. } => {
                        if let Some(fln_env::constants::ConstantInfo::Induct(ind)) =
                            self.txn.env.find(name)
                        {
                            let mut cursor = &ind.base.type_;
                            while let ExprNode::ForallE { body, .. } = cursor.node() {
                                cursor = body;
                            }
                            matches!(cursor.node(), ExprNode::Sort { level } if level.is_never_zero())
                        } else {
                            false
                        }
                    }
                    _ => false,
                };
                if definitely_non_prop {
                    continue;
                }
            }
            // `findLocalDeclWithType?` uses ordinary `isDefEq`, not reducible
            // conversion (Lean/Meta/Tactic/Assumption.lean:16-20). The latest
            // semireducibly matching proof must win for get_elem_tactic too.
            if self.unify_proof_types(&local.type_, &target, budget)? {
                return Ok(Some(Expr::fvar(local.id.clone())));
            }
        }
        Ok(None)
    }

    /// `rfl` on an `Eq`, `HEq` or `Iff` goal: both sides, and for `HEq` both types, are
    /// unified. An `Iff` is the pin's latest `rfl` rule, `exact Iff.rfl` (vendored
    /// src/Init/Core.lean:1042), where the environment declares `Iff.rfl`.
    pub(super) fn rfl_proof_goal(&mut self, goal: ProofGoal) -> Result<(), NatDefinitionElabError> {
        let target = self.whnf(&goal.target)?;
        if let ExprNode::App { f, a: right } = target.node()
            && let ExprNode::App { f: head, a: left } = f.node()
            && matches!(head.node(), ExprNode::Const { name, levels }
                if name == &Name::from_components(["Iff"]) && levels.is_empty())
        {
            let rfl = Name::from_components(["Iff", "rfl"]);
            if self
                .txn
                .env
                .find(&rfl)
                .is_some_and(|info| info.constant_val().level_params.is_empty())
            {
                let (left, right) = (left.clone(), right.clone());
                self.constrain_reflexive(&[(left.clone(), right)])?;
                return self.close_proof_goal(goal, Expr::app(Expr::const_(rfl, Vec::new()), left));
            }
        }
        if let Some((level, alpha, left, beta, right)) = equality::heterogeneous_target(&target) {
            self.constrain_reflexive(&[(alpha.clone(), beta), (left.clone(), right)])?;
            let value = [alpha, left].into_iter().fold(
                Expr::const_(Name::from_components(["HEq", "refl"]), vec![level]),
                Expr::app,
            );
            return self.close_proof_goal(goal, value);
        }
        let (level, alpha, left, right) =
            equality_target(&target).ok_or_else(|| error(TacticError::ApplyMismatch))?;
        self.constrain_reflexive(&[(left.clone(), right)])?;
        let value = Expr::app(
            Expr::app(
                Expr::const_(Name::from_components(["Eq", "refl"]), vec![level]),
                alpha,
            ),
            left,
        );
        self.close_proof_goal(goal, value)
    }

    /// The primitive `eq_refl` candidate is homogeneous equality only. It
    /// must not absorb the later `apply_rfl` candidate's approximation policy:
    /// imported user registrations can occur between native alternatives.
    fn eq_refl_proof_goal(
        &mut self,
        goal: ProofGoal,
        approximate: bool,
    ) -> Result<(), NatDefinitionElabError> {
        let target = self.whnf(&goal.target)?;
        let (level, alpha, left, right) =
            equality_target(&target).ok_or_else(|| error(TacticError::ApplyMismatch))?;
        self.constrain_primitive_reflexivity(&[(left.clone(), right)], approximate)?;
        let value = [alpha, left].into_iter().fold(
            Expr::const_(Name::from_components(["Eq", "refl"]), vec![level]),
            Expr::app,
        );
        self.close_proof_goal(goal, value)
    }

    /// The native `apply_rfl` slice handles Eq and HEq. Other relations need
    /// the imported `[refl]` discrimination tree, so they remain a capability
    /// stop instead of being reported as a proved absence of a reflexivity rule.
    fn apply_rfl_proof_goal(&mut self, goal: ProofGoal) -> Result<(), NatDefinitionElabError> {
        let target = self.whnf(&goal.target)?;
        if let Some((level, alpha, left, beta, right)) = equality::heterogeneous_target(&target) {
            self.constrain_primitive_reflexivity(
                &[(alpha.clone(), beta), (left.clone(), right)],
                true,
            )?;
            let value = [alpha, left].into_iter().fold(
                Expr::const_(Name::from_components(["HEq", "refl"]), vec![level]),
                Expr::app,
            );
            return self.close_proof_goal(goal, value);
        }
        if equality_target(&target).is_some() {
            return self.eq_refl_proof_goal(goal, true);
        }
        if matches!(target.node(), ExprNode::App { f, .. } if matches!(f.node(), ExprNode::App { .. }))
        {
            return Err(error(TacticError::UnsupportedTactic(parser_kind(&[
                "Tactic", "applyRfl",
            ]))));
        }
        Err(error(TacticError::ApplyMismatch))
    }

    fn constrain_primitive_reflexivity(
        &mut self,
        sides: &[(Expr, Expr)],
        approximate: bool,
    ) -> Result<(), NatDefinitionElabError> {
        // `eq_refl` compares under `withAssignableSyntheticOpaque` (vendored
        // `Lean/Elab/Tactic/BuiltinTactic.lean:297-299`); `apply_rfl`'s `approxDefEq` comparison
        // does not (`Lean/Meta/Tactic/Rfl.lean:86`), so it cannot assign `refine`'s `?w`.
        if !approximate
            && self.holds_synthetic_opaque(sides.iter().flat_map(|(left, right)| [left, right]))?
        {
            match self.unify_assigning_synthetic_opaque(sides) {
                Ok(()) => return Ok(()),
                Err(error) if super::instances::nonmatch(&error) => {}
                Err(error) => return Err(error),
            }
        }
        let saved = self.txn.quasi_pattern_approx;
        if approximate {
            self.txn.quasi_pattern_approx = true;
        }
        let pending = self.equations.len();
        let result = sides
            .iter()
            .try_for_each(|(left, right)| self.constrain(left, right));
        self.txn.quasi_pattern_approx = saved;
        result?;
        // Lean's immediate isDefEq must decide the equation now; a suspended
        // equation does not make a successful tactic candidate.
        if self.equations.len() > pending {
            return Err(error(TacticError::ApplyMismatch));
        }
        Ok(())
    }

    /// The two sides of an `Iff`, `Eq` or `HEq` goal under `rfl`'s own order. The pin's `rfl`
    /// macro tries `exact Iff.rfl`, `exact HEq.rfl` and `eq_refl` (vendored
    /// `Init/Core.lean:1042`, `Init/Tactics.lean:430-432`), which compare the sides under the
    /// elaborator's configuration, before `apply_rfl` (`Init/Tactics.lean:427`), whose
    /// `MVarId.applyRfl` compares them under `approxDefEq` (`Lean/Meta/Tactic/Rfl.lean:86`),
    /// with quasi-patterns. The first attempt counts only when it decides every side now: an
    /// equation it leaves pending is the pin's failed `isDefEq`, and the second attempt runs
    /// from the state before the first.
    fn constrain_reflexive(
        &mut self,
        sides: &[(Expr, Expr)],
    ) -> Result<(), NatDefinitionElabError> {
        // Without an expression hole the configuration cannot matter; decide once.
        let mut open = false;
        for (left, right) in sides {
            open |=
                self.instantiate(left)?.has_expr_mvar() || self.instantiate(right)?.has_expr_mvar();
        }
        if !open {
            return sides
                .iter()
                .try_for_each(|(left, right)| self.constrain(left, right));
        }
        // `exact Iff.rfl`, `exact HEq.rfl` and `eq_refl` compare under
        // `withAssignableSyntheticOpaque` (vendored `Lean/Elab/Tactic/ElabTerm.lean:58`,
        // `Lean/Elab/Tactic/BuiltinTactic.lean:297-299`): a named hole on either side, such as
        // `refine`'s `?w`, is assigned as `exact rfl` assigns it, and its goal is then gone.
        // Without such a hole the permission cannot matter, and a comparison it does not decide
        // takes the ordinary attempts below.
        if self.holds_synthetic_opaque(sides.iter().flat_map(|(left, right)| [left, right]))? {
            match self.unify_assigning_synthetic_opaque(sides) {
                Ok(()) => return Ok(()),
                Err(error) if super::instances::nonmatch(&error) => {}
                Err(error) => return Err(error),
            }
        }
        let mut trial = self.clone();
        let pending = trial.equations.len();
        let first = sides
            .iter()
            .try_for_each(|(left, right)| trial.constrain(left, right));
        self.txn.budget.heartbeats_consumed = trial.txn.budget.heartbeats_consumed;
        match first {
            Ok(()) if trial.equations.len() <= pending => {
                *self = trial;
                return Ok(());
            }
            Ok(()) => {}
            Err(error) if super::instances::nonmatch(&error) => {}
            Err(error) => return Err(error),
        }
        let saved = std::mem::replace(&mut self.txn.quasi_pattern_approx, true);
        let second = sides
            .iter()
            .try_for_each(|(left, right)| self.constrain(left, right));
        self.txn.quasi_pattern_approx = saved;
        second
    }

    pub(super) fn close_proof_goal(
        &mut self,
        goal: ProofGoal,
        value: Expr,
    ) -> Result<(), NatDefinitionElabError> {
        self.txn.lctx = goal.lctx;
        self.resolve_instances(false)?;
        self.flush(false)?;
        let mut value = self.instantiate(&value)?;
        if let Some(plan) = self
            .recursion
            .as_mut()
            .and_then(|recursion| recursion.equation_goals.remove(&goal.id))
        {
            value = self.lower_constrained_recursive_calls(&value, &plan)?;
        }
        value = self.lower_deferred_matrix_calls(&value)?;
        if value.has_expr_mvar()
            && !goal.introduced.is_empty()
            && let Some(declaration) = self.txn.mvars.get_decl(&goal.id)
        {
            // An arm of a match can be such a goal, too. What waits in it for the type of a matched
            // numeral, such as `Decidable (a = 1)`, is solved only after the arm has closed: move
            // it out of the arm's scope, as [`Context::accept_match_branch`] does.
            let outer = declaration.lctx.clone();
            let mut body = Typed {
                value,
                type_: self.instantiate(&goal.target)?,
            };
            if goal.introduced.iter().any(LocalDecl::is_let) {
                self.capture_source_bound_metavars(&goal.introduced, &outer, &mut body)?;
            } else {
                self.capture_bound_metavars(&goal.introduced, &outer, &mut body)?;
            }
            value = if self.capture_bound_coercions(&goal.introduced, &outer, &body)? {
                self.instantiate(&body.value)?
            } else {
                body.value
            };
        }
        for local in goal.introduced.into_iter().rev() {
            self.tick()?;
            let domain = self.instantiate(&local.type_)?;
            let abstracted = value
                .abstract_fvar(&local.id, 0)
                .map_err(|_| failure(SourceInferenceError::Scope))?;
            if local.value.is_some()
                && !abstracted.has_loose_bvar(0)
                && self.discarded_lets.contains(&local.id)
            {
                continue;
            }
            value = abstracted;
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
        // This is candidate construction in a private transaction, not a
        // kernel acceptance. The complete command still goes through K1.
        self.txn
            .assign_mvar(
                goal.id,
                value,
                AssignmentJustification::Tactic {
                    tactic_name: Name::from_components(["native_source_proof"]),
                },
            )
            .map_err(|e| {
                failure(SourceInferenceError::Unification(Box::new(
                    UnificationError::Metavariable(e),
                )))
            })?;
        Ok(())
    }

    /// The pin's `with_annotate_state ref tactic` executes the tactic on the
    /// entire visible frontier, including an empty one. Its reference is
    /// source metadata, not a second tactic to execute. Preserve the existing
    /// observer's initial-state query at that reference; the instruction
    /// barrier keeps all resulting goals available to the outer continuation.
    fn start_annotated_tactic<'a>(
        &mut self,
        proof: &mut ProofState<'a>,
        args: &'a [Syntax],
    ) -> Result<(), NatDefinitionElabError> {
        // The builtin uses Syntax.getArg, not a quotation pattern. Missing
        // children therefore become missing syntax; the keyword and any
        // surplus children are not interpreted.
        static MISSING: Syntax = Syntax::Missing;
        let reference = args.get(1).unwrap_or(&MISSING);
        let body = args.get(2).unwrap_or(&MISSING);
        if self.observes_goal(Some(reference), proof.extent.as_deref())? {
            let mut goals = Vec::new();
            for work in proof.work.iter().rev() {
                self.tick()?;
                match work {
                    Work::EndScript(..)
                    | Work::EndControl(_)
                    | Work::EndAttempt(_)
                    | Work::EndOptions(_) => break,
                    Work::Goal(goal) if !self.txn.mvars.is_assigned(&goal.id) => {
                        goals.push(goal.clone());
                    }
                    _ => {}
                }
            }
            self.observe_goals(&goals)?;
        }
        proof.cursor += 1;
        self.start_macro_scope(proof, vec![body])
    }

    fn start_parenthesized_tactic<'a>(
        &mut self,
        proof: &mut ProofState<'a>,
        args: &'a [Syntax],
    ) -> Result<(), NatDefinitionElabError> {
        let [open, body, close] = args else {
            return Err(error(TacticError::MalformedScript));
        };
        expect_atom(open, "(", "parenthesized tactic opening")?;
        expect_atom(close, ")", "parenthesized tactic closing")?;
        let body = self.proof_instructions(body)?;
        self.start_macro_scope(proof, body)
    }

    pub(super) fn advance_proof<'a>(
        &mut self,
        proof: &mut ProofState<'a>,
    ) -> Result<ProofAction<'a>, NatDefinitionElabError> {
        loop {
            self.tick()?;
            if let Some(spec) = self.next_any_goal_attempt(proof)? {
                return Ok(ProofAction::Attempt(spec));
            }
            if matches!(
                proof.work.last(),
                None | Some(
                    Work::EndScript(..)
                        | Work::EndControl(_)
                        | Work::EndAttempt(_)
                        | Work::EndOptions(_)
                )
            ) {
                self.skip_empty_goal_controls(proof)?;
                if let Some(&instruction) = proof.instructions.get(proof.cursor) {
                    if self.imported_tactic(proof, instruction)? {
                        continue;
                    }
                    if instruction.kind() == Some(&parser_kind(&["Tactic", "traceState"]))
                        || instruction.kind() == Some(&parser_kind(&["Tactic", "traceMessage"]))
                        || instruction.kind() == Some(&conv::conv_kind("convTrace_state"))
                    {
                        self.trace_proof_state(proof, instruction)?;
                        proof.cursor += 1;
                        continue;
                    }
                    if let Syntax::Node { kind, args, .. } = instruction
                        && (kind == &conv::conv_kind("nestedTacticCore")
                            || kind == &conv::conv_kind("convTactic"))
                    {
                        proof.cursor += 1;
                        self.start_conv_bridge(proof, kind, args)?;
                        continue;
                    }
                    if extensionality::is_empty(instruction) {
                        self.require_declared_tactic(&["tacticFunext___"])?;
                        proof.cursor += 1;
                        continue;
                    }
                    if let Some(spec) = self.backtrack_instruction(instruction)? {
                        proof.cursor += 1;
                        return Ok(ProofAction::Attempt(spec));
                    }
                    // `done` with no goal left succeeds, as `skip` does (`evalDone`,
                    // `Lean/Elab/Tactic/BuiltinTactic.lean`).
                    if instruction.kind() == Some(&parser_kind(&["Tactic", "skip"]))
                        || instruction.kind() == Some(&parser_kind(&["Tactic", "done"]))
                        || instruction.kind() == Some(&conv::conv_kind("skip"))
                        || instruction.kind() == Some(&conv::conv_kind("convDone"))
                    {
                        proof.cursor += 1;
                        continue;
                    }
                    if let Syntax::Node { kind, args, .. } = instruction
                        && kind == &parser_kind(&["Tactic", "fail"])
                    {
                        return Err(control::explicit_failure(args)?);
                    }
                    if let Syntax::Node { kind, args, .. } = instruction
                        && kind == &parser_kind(&["Tactic", "paren"])
                    {
                        proof.cursor += 1;
                        self.start_parenthesized_tactic(proof, args)?;
                        continue;
                    }
                    if let Syntax::Node { kind, args, .. } = instruction
                        && kind == &parser_kind(&["Tactic", "withAnnotateState"])
                    {
                        self.start_annotated_tactic(proof, args)?;
                        continue;
                    }
                    if let Syntax::Node { kind, args, .. } = instruction
                        && control::is_scope(kind)
                    {
                        self.start_tactic_scope(proof, kind, args)?;
                        continue;
                    }
                }
            }
            let Some(work) = proof.work.pop() else {
                self.skip_empty_goal_controls(proof)?;
                if proof.cursor != proof.instructions.len() {
                    return Err(no_goals(proof.instructions.get(proof.cursor).copied()));
                }
                if proof.owned_frame.is_some() {
                    return Ok(ProofAction::OwnedComplete(
                        imported_macros::TacticCompletion::Frontier(Vec::new()),
                    ));
                }
                self.observe_proof_end(proof.extent.as_deref(), &[])?;
                self.txn.lctx = proof.saved.clone();
                let value = self.instantiate(&proof.root)?;
                return Ok(ProofAction::Complete(Typed {
                    value,
                    type_: proof.target.clone(),
                }));
            };
            let mut goal = match work {
                Work::EndAttempt(index) => {
                    self.skip_empty_goal_controls(proof)?;
                    if proof.cursor != proof.instructions.len() {
                        return Err(no_goals(proof.instructions.get(proof.cursor).copied()));
                    }
                    return Ok(ProofAction::AttemptComplete(index));
                }
                Work::EndControl(index) => {
                    self.finish_goal_control(proof, index, Vec::new())?;
                    continue;
                }
                Work::EndOptions(scope) => {
                    self.finish_tactic_options(proof, *scope)?;
                    continue;
                }
                Work::Term(mut goal, syntax, source) => {
                    self.txn.lctx = goal.lctx.clone();
                    goal.target = self.instantiate(&goal.target)?;
                    return Ok(ProofAction::MatchTerm {
                        syntax,
                        goal,
                        source,
                    });
                }
                Work::NestedAnonymous(mut goal, rest_id, nested, generalizing) => {
                    self.txn.lctx = goal.lctx.clone();
                    goal.target = self.instantiate(&goal.target)?;
                    let nested_parts = matching::MatchParts::nested_anonymous(nested, generalizing);
                    self.eliminate_proof_goal_with_indices(
                        proof,
                        goal,
                        &eliminate::EliminationSyntax::Match(nested_parts, None),
                        false,
                        Some(&rest_id),
                        None,
                    )?;
                    continue;
                }
                Work::Script(goal, instructions) => {
                    let parent = std::mem::replace(&mut proof.instructions, instructions);
                    let cursor = std::mem::replace(&mut proof.cursor, 0);
                    proof.work.push(Work::EndScript(parent, cursor));
                    goal
                }
                Work::EliminationPreTactic(goal, pre_tactic) => {
                    self.start_elimination_pre_tactic(proof, goal, pre_tactic)?;
                    continue;
                }
                Work::EndScript(instructions, cursor) => {
                    self.skip_empty_goal_controls(proof)?;
                    if proof.cursor != proof.instructions.len() {
                        return Err(no_goals(proof.instructions.get(proof.cursor).copied()));
                    }
                    proof.instructions = instructions;
                    proof.cursor = cursor;
                    continue;
                }
                Work::Rewrite(goal, mut remaining, close) => {
                    self.txn.lctx = goal.lctx.clone();
                    if let Some(rule) = remaining.pop_front() {
                        return Ok(ProofAction::Rewrite {
                            goal,
                            rule,
                            remaining,
                            close,
                        });
                    }
                    if close && self.rewrite_reflexivity(&goal)? {
                        continue;
                    }
                    goal
                }
                Work::Close(goal, term) => {
                    let hb0 = self.txn.budget.heartbeats_consumed;
                    self.close_proof_goal(goal, term)?;
                    let hb1 = self.txn.budget.heartbeats_consumed;
                    if hb1.saturating_sub(hb0) >= 2000 && std::env::var_os("FLN_TRACE_HB").is_some()
                    {
                        eprintln!("[FLN_TRACE_HB] Close delta={} total={}", hb1 - hb0, hb1);
                    }
                    continue;
                }
                Work::Goal(goal) => goal,
            };
            if self.txn.mvars.is_assigned(&goal.id) {
                continue;
            }
            self.txn.lctx = goal.lctx.clone();
            goal.target = self.instantiate(&goal.target)?;
            let instruction = proof.instructions.get(proof.cursor).copied();
            if self.observes_goal(instruction, proof.extent.as_deref())? {
                let mut visible = vec![goal.clone()];
                for pending in proof.work.iter().rev() {
                    self.tick()?;
                    match pending {
                        Work::EndScript(..)
                        | Work::EndControl(_)
                        | Work::EndAttempt(_)
                        | Work::EndOptions(_) => break,
                        Work::Goal(other) if !self.txn.mvars.is_assigned(&other.id) => {
                            visible.push(other.clone());
                        }
                        _ => {}
                    }
                }
                self.observe_goals(&visible)?;
            }
            let Some(instruction) = instruction else {
                if let Some(index) = self.suspend_attempt(proof, &goal)? {
                    return Ok(ProofAction::AttemptComplete(index));
                }
                if self.suspend_goal_control(proof, &goal)? {
                    continue;
                }
                if self.suspend_tactic_options(proof, &goal)? {
                    continue;
                }
                if let Some(frontier) = proof.open_frontier(&goal) {
                    return Ok(ProofAction::OwnedComplete(frontier));
                }
                let count = 1 + proof.work.iter().filter(|row| matches!(row, Work::Goal(goal) if !self.txn.mvars.is_assigned(&goal.id))).count();
                return Err(error(TacticError::UnsolvedGoals { count }));
            };
            // Give the runtime macro driver the complete visible frontier,
            // before any native tactic or lexical control consumes this step.
            proof.work.push(Work::Goal(goal));
            if self.imported_tactic(proof, instruction)? {
                continue;
            }
            let Some(Work::Goal(goal)) = proof.work.pop() else {
                return Err(failure(SourceInferenceError::Scope));
            };
            let hb0 = self.txn.budget.heartbeats_consumed;
            let instr_kind = format!("{:?}", instruction.kind());
            let instr_pos = self.syntax_original_offset(instruction).map_or(0, |p| p.0);
            if let Some(action) = self.advance_builtin_proof(proof, goal, instruction)? {
                let hb1 = self.txn.budget.heartbeats_consumed;
                if hb1.saturating_sub(hb0) >= 2000 && std::env::var_os("FLN_TRACE_HB").is_some() {
                    eprintln!(
                        "[FLN_TRACE_HB] Tactic(action) kind={} pos={} delta={} total={}",
                        instr_kind,
                        instr_pos,
                        hb1 - hb0,
                        hb1
                    );
                }
                return Ok(action);
            }
            let hb1 = self.txn.budget.heartbeats_consumed;
            if hb1.saturating_sub(hb0) >= 2000 && std::env::var_os("FLN_TRACE_HB").is_some() {
                eprintln!(
                    "[FLN_TRACE_HB] Tactic kind={} pos={} delta={} total={}",
                    instr_kind,
                    instr_pos,
                    hb1 - hb0,
                    hb1
                );
            }
        }
    }

    /// Imported alternatives run before entering this native dispatch. An owned
    /// macro callback must not retain the large builtin dispatch's local frame.
    #[inline(never)]
    fn advance_builtin_proof<'a>(
        &mut self,
        proof: &mut ProofState<'a>,
        goal: ProofGoal,
        instruction: &'a Syntax,
    ) -> Result<Option<ProofAction<'a>>, NatDefinitionElabError> {
        if let Syntax::Node { kind, args, .. } = instruction
            && kind == &parser_kind(&["Tactic", "withAnnotateState"])
        {
            proof.work.push(Work::Goal(goal));
            self.start_annotated_tactic(proof, args)?;
            return Ok(None);
        }
        if let Syntax::Node { kind, args, .. } = instruction
            && control::is_scope(kind)
        {
            // Finish the preceding tactic's queued branches and close
            // actions before changing lexical state for this instruction.
            proof.work.push(Work::Goal(goal));
            self.start_tactic_scope(proof, kind, args)?;
            return Ok(None);
        }
        proof.cursor += 1;
        let Syntax::Node { kind, args, .. } = instruction else {
            return Err(error(TacticError::MalformedScript));
        };
        if let Some(sink) = &self.source_scope.trace_sink {
            let mut rec = fln_core::trace_port::TraceRecord::new(
                fln_core::trace_port::TracePhaseTag::Elaborate,
                fln_core::trace_port::TraceEventKind::TacticStep,
                fln_core::trace_port::TraceCompleteness::Observed,
                format!(
                    "tactic `{}` (step={})",
                    kind.to_display_string(),
                    proof.cursor
                ),
            )
            .with_target(kind.clone())
            .with_cost(1, 0);
            if let Some(module) = &self.source_scope.source_module {
                rec = rec.with_module(module.to_display_string());
            }
            if !self.source_scope.namespace.is_anonymous() {
                rec = rec.with_decl(self.source_scope.namespace.clone());
            }
            if let Some(site) = &self.source_scope.source_site {
                let offset = site.syntax_offset(BytePos(0)).unwrap_or(site.offset);
                if let Some(position) = site.view.normalized().position_of(offset) {
                    rec = rec.with_pos(position.line as u32, position.scalar_column as u32);
                }
            }
            sink.emit(rec);
        }
        if let Some(spec) = self.backtrack_instruction(instruction)? {
            proof.work.push(Work::Goal(goal));
            return Ok(Some(ProofAction::Attempt(spec)));
        } else if conv::is_conv_kind(kind) {
            self.conv_instruction(proof, goal, instruction)?;
        } else if kind == &parser_kind(&["Tactic", "paren"]) {
            proof.work.push(Work::Goal(goal));
            self.start_parenthesized_tactic(proof, args)?;
        } else if kind == &parser_kind(&["Tactic", "skip"]) {
            proof.work.push(Work::Goal(goal));
        } else if kind == &parser_kind(&["Tactic", "as_aux_lemma"]) {
            let [keyword, arrow, body] = args.as_slice() else {
                return Err(error(TacticError::MalformedScript));
            };
            expect_atom(keyword, "as_aux_lemma", "auxiliary lemma tactic")?;
            expect_atom(arrow, "=>", "auxiliary lemma body")?;
            self.require_declared_tactic(&["Lean", "Parser", "Tactic", "as_aux_lemma"])?;
            return Ok(Some(ProofAction::AuxLemma { goal, body }));
        } else if kind == &parser_kind(&["Tactic", "traceState"])
            || kind == &parser_kind(&["Tactic", "traceMessage"])
        {
            proof.work.push(Work::Goal(goal));
            self.trace_proof_state(proof, instruction)?;
        } else if kind == &parser_kind(&["Tactic", "guardTarget"])
            || kind == &parser_kind(&["Tactic", "guardTargetConv"])
        {
            let [keyword, relation, expected] = args.as_slice() else {
                return Err(error(TacticError::MalformedScript));
            };
            expect_atom(keyword, "guard_target", "guard_target keyword")?;
            let in_conv = kind == &parser_kind(&["Tactic", "guardTargetConv"]);
            self.require_declared_tactic(&[
                "Lean",
                "Parser",
                "Tactic",
                if in_conv {
                    "guardTargetConv"
                } else {
                    "guardTarget"
                },
            ])?;
            let relation = guard::relation(relation)?;
            let target = if in_conv {
                self.txn.lctx = goal.lctx.clone();
                // The pin's Conv.getLhs inspects the focused expression, not lhs = ?rhs.
                self.conv_sides(&goal)?.2
            } else {
                goal.target.clone()
            };
            if !self.guard_target_matches(&goal, &target, relation, expected)? {
                return Err(error(TacticError::GuardTargetMismatch));
            }
            proof.work.push(Work::Goal(goal));
        } else if kind == &parser_kind(&["Tactic", "guardExpr"])
            || kind == &parser_kind(&["Tactic", "guardExprConv"])
        {
            let [keyword, left, relation, right] = args.as_slice() else {
                return Err(error(TacticError::MalformedScript));
            };
            expect_atom(keyword, "guard_expr", "guard_expr keyword")?;
            self.require_declared_tactic(&[
                "Lean",
                "Parser",
                "Tactic",
                if kind == &parser_kind(&["Tactic", "guardExprConv"]) {
                    "guardExprConv"
                } else {
                    "guardExpr"
                },
            ])?;
            let relation = guard::relation(relation)?;
            if !self.guard_expr_holds(&goal, left, relation, right)? {
                return Err(error(TacticError::GuardExprMismatch));
            }
            proof.work.push(Work::Goal(goal));
        } else if kind == &parser_kind(&["Tactic", "guardHyp"])
            || kind == &parser_kind(&["Tactic", "guardHypConv"])
        {
            self.require_declared_tactic(&[
                "Lean",
                "Parser",
                "Tactic",
                if kind == &parser_kind(&["Tactic", "guardHypConv"]) {
                    "guardHypConv"
                } else {
                    "guardHyp"
                },
            ])?;
            self.guard_hypothesis(&goal, args)?;
            proof.work.push(Work::Goal(goal));
        } else if kind == &parser_kind(&["Tactic", "fail"]) {
            return Err(control::explicit_failure(args)?);
        } else if kind == &parser_kind(&["Tactic", "done"]) {
            // An unsolved goal reaches `done`: it fails, and `first` may catch that.
            let [keyword] = args.as_slice() else {
                return Err(error(TacticError::MalformedScript));
            };
            expect_atom(keyword, "done", "done")?;
            let count = 1 + proof
                .work
                .iter()
                .filter(
                    |row| matches!(row, Work::Goal(goal) if !self.txn.mvars.is_assigned(&goal.id)),
                )
                .count();
            return Err(error(TacticError::UnsolvedGoals { count }));
        } else if kind == &parser_kind(&["Tactic", "tactic_<;>_"]) {
            let [left, separator, right] = args.as_slice() else {
                return Err(error(TacticError::MalformedScript));
            };
            expect_atom(separator, "<;>", "goal sequencing operator")?;
            self.start_goal_sequence(proof, goal, left, right)?;
        } else if kind == &parser_kind(&["Tactic", "tacticSeqBracketed"]) {
            // The pin's `evalTacticSeqBracketed` runs its tactics under `closeUsingOrAdmit`:
            // on the main goal alone, which they must close, as `·` does.
            self.start_goal_control(proof, goal, instruction, control::Mode::Solve)?;
        } else if let Some(mode) = control::mode(kind) {
            let [keyword, sequence] = args.as_slice() else {
                return Err(error(TacticError::MalformedScript));
            };
            // `·` is its own `cdotTk` node.
            let keyword = if control::is_cdot(kind) {
                &expect_node(keyword, &Name::from_components(["Lean", "cdotTk"]), 1, "·")?[0]
            } else {
                keyword
            };
            // `cdotTk := unicode("· ", ". ")`: the ASCII dot is the same focus.
            let ascii_cdot =
                control::is_cdot(kind) && matches!(keyword, Syntax::Atom { val, .. } if val == ".");
            if !ascii_cdot {
                expect_atom(keyword, mode.keyword(), "goal control keyword")?;
            }
            match mode {
                control::Mode::RepeatPrime => {
                    self.require_declared_tactic(&["Lean", "Parser", "Tactic", "repeat'"])?;
                }
                control::Mode::Repeat1Prime => {
                    self.require_declared_tactic(&["Lean", "Parser", "Tactic", "repeat1'"])?;
                }
                _ => {}
            }
            self.start_goal_control(proof, goal, sequence, mode)?;
        } else if kind == &parser_kind(&["Tactic", "tacticHave__"])
            || kind == &parser_kind(&["Tactic", "tacticLet__"])
        {
            // The default configuration of `"have" letConfig letDecl` and
            // `"let" letConfig letDecl`.
            let opaque = kind == &parser_kind(&["Tactic", "tacticHave__"]);
            let [keyword, config, declaration] = args.as_slice() else {
                return Err(error(TacticError::MalformedScript));
            };
            expect_atom(
                keyword,
                if opaque { "have" } else { "let" },
                "local tactic declaration",
            )?;
            let options = expect_node(
                config,
                &parser_kind(&["Term", "letConfig"]),
                1,
                "local tactic configuration",
            )?;
            expect_empty_null(&options[0], "default local configuration")?;
            if needs_refine_lift_local_decl(declaration) {
                self.local_let_proof_goal(
                    proof,
                    goal,
                    opaque,
                    keyword,
                    config,
                    declaration,
                    false,
                )?;
                return Ok(None);
            }
            let (name, annotation, value) = local_declaration(declaration, opaque)?;
            let name = self.local_binder_name(name)?;
            return Ok(Some(ProofAction::Binding {
                goal,
                binding: LocalBinding {
                    name,
                    opaque,
                    replaces: None,
                },
                annotation,
                value,
            }));
        } else if kind == &parser_kind(&["Tactic", "tacticHave'"])
            || kind == &parser_kind(&["Tactic", "tacticLet'__"])
        {
            // `macro (name := tacticHave') "have'" c:letConfig d:letDecl : tactic =>
            //   `(tactic| refine_lift' have $c:letConfig $d:letDecl; ?_)`
            // `macro "let'" c:letConfig d:letDecl : tactic =>
            //   `(tactic| refine_lift' let $c:letConfig $d:letDecl; ?_)`
            // (vendored src/Init/Tactics.lean:996-998).
            let opaque = kind == &parser_kind(&["Tactic", "tacticHave'"]);
            let [keyword, config, declaration] = args.as_slice() else {
                return Err(error(TacticError::MalformedScript));
            };
            expect_atom(
                keyword,
                if opaque { "have'" } else { "let'" },
                "local tactic declaration",
            )?;
            self.require_declared_tactic(&[
                "Lean",
                "Parser",
                "Tactic",
                if opaque {
                    "tacticHave'"
                } else {
                    "tacticLet'__"
                },
            ])?;
            let options = expect_node(
                config,
                &parser_kind(&["Term", "letConfig"]),
                1,
                "local tactic configuration",
            )?;
            expect_empty_null(&options[0], "default local configuration")?;
            let term_keyword = Syntax::atom(
                fln_syntax::source::SourceInfo::None,
                if opaque { "have" } else { "let" },
            );
            self.local_let_proof_goal(
                proof,
                goal,
                opaque,
                &term_keyword,
                config,
                declaration,
                true,
            )?;
            return Ok(None);
        } else if kind == &parser_kind(&["Tactic", "replace"]) {
            // `replace decl` (`evalReplace`, vendored src/Lean/Elab/Tactic/BuiltinTactic.lean)
            // is `have decl`, after which the hypothesis that had the name is cleared when
            // nothing still reads it (`tryClearMany`).
            let [keyword, declaration] = args.as_slice() else {
                return Err(error(TacticError::MalformedScript));
            };
            expect_atom(keyword, "replace", "replace keyword")?;
            self.require_declared_tactic(&["Lean", "Parser", "Tactic", "replace"])?;
            if needs_refine_lift_local_decl(declaration) {
                let replaces = local_declaration_name(declaration, true).and_then(|name| {
                    goal.lctx
                        .find_by_user_name(&name)
                        .map(|local| local.id.clone())
                });
                let have_keyword = Syntax::atom(fln_syntax::source::SourceInfo::None, "have");
                let empty_config = Syntax::node(
                    parser_kind(&["Term", "letConfig"]),
                    vec![Syntax::node(Name::from_components(["null"]), Vec::new())],
                );
                self.local_let_proof_goal(
                    proof,
                    goal,
                    true,
                    &have_keyword,
                    &empty_config,
                    declaration,
                    false,
                )?;
                if let Some(replaced) = replaces
                    && matches!(proof.work.last(), Some(Work::Goal(_)))
                {
                    let Some(Work::Goal(continuation)) = proof.work.pop() else {
                        unreachable!("checked continuation goal");
                    };
                    self.try_clear_proof_local(proof, continuation, replaced)?;
                }
                return Ok(None);
            }
            let (name, annotation, value) = local_declaration(declaration, true)?;
            let name = self.local_binder_name(name)?;
            let replaces = goal
                .lctx
                .find_by_user_name(&name)
                .map(|local| local.id.clone());
            return Ok(Some(ProofAction::Binding {
                goal,
                binding: LocalBinding {
                    name,
                    opaque: true,
                    replaces,
                },
                annotation,
                value,
            }));
        } else if kind == &parser_kind(&["Tactic", "tacticSuffices_"]) {
            let [keyword, declaration] = args.as_slice() else {
                return Err(error(TacticError::MalformedScript));
            };
            expect_atom(keyword, "suffices", "suffices keyword")?;
            self.require_declared_tactic(&["Lean", "Parser", "Tactic", "tacticSuffices_"])?;
            self.suffices_proof_goal(proof, goal, keyword, declaration)?;
        } else if kind == &parser_kind(&["Tactic", "specialize"]) {
            let [keyword, term] = args.as_slice() else {
                return Err(error(TacticError::MalformedScript));
            };
            expect_atom(keyword, "specialize", "specialize keyword")?;
            self.require_declared_tactic(&["Lean", "Parser", "Tactic", "specialize"])?;
            return Ok(Some(ProofAction::Specialize { goal, term }));
        } else if kind == &parser_kind(&["Tactic", "rintro"]) {
            self.rintro_proof_goal(proof, goal, args)?;
        } else if kind == &parser_kind(&["Tactic", "obtain"]) {
            self.obtain_proof_goal(proof, goal, args)?;
        } else if kind == &parser_kind(&["Tactic", "rcases"]) {
            self.rcases_proof_goal(proof, goal, args)?;
        } else if kind == &Name::from_components(["Lean", "Elab", "Tactic", "Ext", "ext"])
            || kind == &Name::from_components(["Lean", "Elab", "Tactic", "Ext", "tacticExt1___"])
        {
            self.ext_proof_goal(proof, goal, kind, args)?;
        } else if kind == &parser_kind(&["Tactic", "refine"])
            || kind == &parser_kind(&["Tactic", "refine'"])
        {
            let placeholders = kind == &parser_kind(&["Tactic", "refine'"]);
            let [keyword, term] = args.as_slice() else {
                return Err(error(TacticError::MalformedScript));
            };
            expect_atom(
                keyword,
                if placeholders { "refine'" } else { "refine" },
                "refinement tactic",
            )?;
            if placeholders {
                self.require_declared_tactic(&["Lean", "Parser", "Tactic", "refine'"])?;
            }
            return Ok(Some(ProofAction::Refine {
                syntax: term,
                goal,
                placeholders,
            }));
        } else if kind == &Name::from_components(["tacticBy_cases_:_"]) {
            let [keyword, binder, proposition] = args.as_slice() else {
                return Err(error(TacticError::MalformedScript));
            };
            expect_atom(keyword, "by_cases", "decidable case split")?;
            let name = match expect_null_args(binder, "case evidence name")? {
                // The pin's unnamed `by_cases p` binds a hygienic `h✝`: usable by
                // `assumption`, never by a source `h` ("Unknown identifier `h`").
                [] => self.fresh_inaccessible(&Name::from_components(["h"]))?,
                [Syntax::Ident { val, .. }, colon]
                    if !val.is_anonymous() && val.parent().is_anonymous() =>
                {
                    expect_atom(colon, ":", "case evidence annotation")?;
                    val.clone()
                }
                _ => return Err(error(TacticError::MalformedScript)),
            };
            return Ok(Some(ProofAction::Cases {
                goal,
                name,
                proposition,
                branches: None,
            }));
        } else if kind == &parser_kind(&["Tactic", "tacIfThenElse"]) {
            let [if_kw, proposition, then_kw, yes_seq, else_kw, no_seq] = args.as_slice() else {
                return Err(error(TacticError::MalformedScript));
            };
            expect_atom(if_kw, "if", "conditional tactic keyword")?;
            expect_atom(then_kw, "then", "conditional tactic then")?;
            expect_atom(else_kw, "else", "conditional tactic else")?;
            let name = self.fresh_inaccessible(&Name::from_components(["h"]))?;
            return Ok(Some(ProofAction::Cases {
                goal,
                name,
                proposition,
                branches: Some((yes_seq, no_seq)),
            }));
        } else if kind == &parser_kind(&["Tactic", "tacDepIfThenElse"]) {
            let [
                if_kw,
                binder,
                colon,
                proposition,
                then_kw,
                yes_seq,
                else_kw,
                no_seq,
            ] = args.as_slice()
            else {
                return Err(error(TacticError::MalformedScript));
            };
            expect_atom(if_kw, "if", "dependent conditional tactic keyword")?;
            expect_atom(colon, ":", "dependent conditional tactic colon")?;
            expect_atom(then_kw, "then", "dependent conditional tactic then")?;
            expect_atom(else_kw, "else", "dependent conditional tactic else")?;
            let [binder_inner] = expect_node(
                binder,
                &Name::from_components(["Lean", "binderIdent"]),
                1,
                "dependent conditional hypothesis name",
            )?
            else {
                return Err(error(TacticError::MalformedScript));
            };
            let name = match binder_inner {
                Syntax::Ident { val, .. } if !val.is_anonymous() && val.parent().is_anonymous() => {
                    val.clone()
                }
                Syntax::Node { kind, .. } if kind == &parser_kind(&["Term", "hole"]) => {
                    self.fresh_inaccessible(&Name::from_components(["h"]))?
                }
                _ => return Err(error(TacticError::MalformedScript)),
            };
            return Ok(Some(ProofAction::Cases {
                goal,
                name,
                proposition,
                branches: Some((yes_seq, no_seq)),
            }));
        } else if kind == &parser_kind(&["Tactic", "falseOrByContra"]) {
            let [keyword] = args.as_slice() else {
                return Err(error(TacticError::MalformedScript));
            };
            expect_atom(
                keyword,
                "false_or_by_contra",
                "contradiction preparation tactic",
            )?;
            self.false_or_by_contra_proof_goal(proof, goal)?;
        } else if kind == &parser_kind(&["Tactic", "tacticExfalso"]) {
            let [keyword] = args.as_slice() else {
                return Err(error(TacticError::MalformedScript));
            };
            expect_atom(keyword, "exfalso", "exfalso tactic")?;
            let instance_start = self.instance_goals.len();
            let term = self.constant(&Name::from_components(["False", "elim"]))?;
            self.apply_proof_term(proof, goal, term, instance_start)?;
        } else if kind == &parser_kind(&["Tactic", "tacticNofun"]) {
            let [keyword] = args.as_slice() else {
                return Err(error(TacticError::MalformedScript));
            };
            expect_atom(keyword, "nofun", "empty function tactic")?;
            self.require_declared_tactic(&["Lean", "Parser", "Tactic", "tacticNofun"])?;
            // Mirror `macro "nofun" : tactic => `(tactic| exact nofun)` (`Init/Tactics.lean:1347`).
            static NOFUN_TERM: std::sync::OnceLock<Syntax> = std::sync::OnceLock::new();
            let syntax = NOFUN_TERM.get_or_init(|| {
                Syntax::node(
                    parser_kind(&["Term", "nofun"]),
                    vec![Syntax::atom(fln_syntax::source::SourceInfo::None, "nofun")],
                )
            });
            return Ok(Some(ProofAction::Term {
                syntax,
                goal,
                apply: false,
            }));
        } else if kind == &parser_kind(&["Tactic", "tacticInfer_instance"]) {
            let [keyword] = args.as_slice() else {
                return Err(error(TacticError::MalformedScript));
            };
            expect_atom(keyword, "infer_instance", "instance synthesis tactic")?;
            self.txn.lctx = goal.lctx.clone();
            if let Err(problem) = self.validate_instance_binder(&goal.target) {
                if matches!(
                    problem,
                    NatDefinitionElabError::Inference(SourceInferenceError::InvalidInstanceBinder)
                ) {
                    return Err(error(TacticError::NoMatchingAssumption));
                }
                return Err(problem);
            }
            let value = self.instance_hole(goal.target.clone())?;
            self.resolve_instances(true)?;
            let hole_id = match value.node() {
                ExprNode::MVar { id } => Some(id.clone()),
                _ => None,
            };
            let value = self.instantiate(&value)?;
            if value.has_expr_mvar() || value.has_level_mvar() {
                return Err(match hole_id {
                    Some(id) => self.instance_synthesis_failure(&id)?,
                    None => failure(SourceInferenceError::InstanceSynthesisRequired(None)),
                });
            }
            self.close_proof_goal(goal, value)?;
        } else if kind == &parser_kind(&["Tactic", "decide"])
            || kind == &parser_kind(&["Tactic", "nativeDecide"])
        {
            let native_tactic = kind == &parser_kind(&["Tactic", "nativeDecide"]);
            let [keyword, config] = args.as_slice() else {
                return Err(error(TacticError::MalformedScript));
            };
            expect_atom(
                keyword,
                if native_tactic {
                    "native_decide"
                } else {
                    "decide"
                },
                "decision proof tactic",
            )?;
            if native_tactic {
                // `syntax (name := nativeDecide) "native_decide" optConfig : tactic`
                // (`Init/Tactics.lean:1482`). A world whose imports do not reach
                // `Init.Tactics` lacks it, and the pin does not read the word as a tactic.
                let syntax = Name::from_components(["Lean", "Parser", "Tactic", "nativeDecide"]);
                if !self.txn.env.contains(&syntax) {
                    return Err(failure(SourceInferenceError::UnknownConstant(syntax)));
                }
            }
            self.decision_instruction(proof, goal, instruction, keyword, config, native_tactic)?;
        } else if kind == &parser_kind(&["Tactic", "constructor"])
            || kind == &parser_kind(&["Tactic", "left"])
            || kind == &parser_kind(&["Tactic", "right"])
        {
            let (keyword, selected, actual) = if kind == &parser_kind(&["Tactic", "left"]) {
                let [actual] = args.as_slice() else {
                    return Err(error(TacticError::MalformedScript));
                };
                ("left", Some(0), actual)
            } else if kind == &parser_kind(&["Tactic", "right"]) {
                let [actual] = args.as_slice() else {
                    return Err(error(TacticError::MalformedScript));
                };
                ("right", Some(1), actual)
            } else {
                // `syntax (name := constructor) "constructor" optConfig : tactic`
                // (`Init/Tactics.lean:296` at v4.36.0).
                let [actual, config] = args.as_slice() else {
                    return Err(error(TacticError::MalformedScript));
                };
                let config = expect_node(
                    config,
                    &parser_kind(&["Tactic", "optConfig"]),
                    1,
                    "constructor config",
                )?;
                expect_empty_null(&config[0], "unsupported constructor config")?;
                ("constructor", None, actual)
            };
            expect_atom(actual, keyword, "constructor tactic")?;
            self.construct_proof_goal(proof, goal, selected)?;
        } else if kind == &parser_kind(&["Tactic", "contradiction"]) {
            let [keyword] = args.as_slice() else {
                return Err(error(TacticError::MalformedScript));
            };
            expect_atom(keyword, "contradiction", "contradiction tactic")?;
            self.contradict_proof_goal(goal)?;
        } else if kind == &parser_kind(&["Tactic", "injection"]) {
            self.inject_proof_goal(proof, goal, args)?;
        } else if kind == &parser_kind(&["Tactic", "injections"]) {
            self.injections_proof_goal(proof, goal, args)?;
        } else if kind == &parser_kind(&["Tactic", "substEqs"]) {
            let [keyword] = args.as_slice() else {
                return Err(error(TacticError::MalformedScript));
            };
            expect_atom(keyword, "subst_eqs", "equality elimination tactic")?;
            self.substitute_equations(proof, goal)?;
        } else if kind == &parser_kind(&["Tactic", "substVars"]) {
            let [keyword] = args.as_slice() else {
                return Err(error(TacticError::MalformedScript));
            };
            expect_atom(keyword, "subst_vars", "variable substitution tactic")?;
            self.substitute_variables(proof, goal)?;
        } else if kind == &parser_kind(&["Tactic", "subst"]) {
            let [keyword, names] = args.as_slice() else {
                return Err(error(TacticError::MalformedScript));
            };
            expect_atom(keyword, "subst", "substitution tactic")?;
            let names = expect_null_args(names, "substituted names")?;
            if names.is_empty() {
                return Err(error(TacticError::MalformedScript));
            }
            // The pin's forEachVar resolves each argument in the successor context.
            // Keep the pending closes on the work stack for dependent transports.
            proof.work.push(Work::Goal(goal));
            for name in names {
                let Syntax::Ident { val, .. } = name else {
                    return Err(error(TacticError::MalformedScript));
                };
                let Some(Work::Goal(current)) = proof.work.pop() else {
                    return Err(failure(SourceInferenceError::Scope));
                };
                self.substitute_proof_goal(proof, current, val)?;
            }
        } else if kind == &parser_kind(&["Tactic", "cases"])
            || kind == &parser_kind(&["Tactic", "induction"])
        {
            let induction = kind == &parser_kind(&["Tactic", "induction"]);
            let raw_targets = eliminate::targets(args, induction)?;
            let mut targets = Vec::with_capacity(raw_targets.len());
            for (expression, binder) in raw_targets {
                let equation = match binder {
                    None => None,
                    Some(Syntax::Ident { val, .. }) => Some(val.clone()),
                    Some(_) => Some(self.fresh_inaccessible(&Name::from_components(["h"]))?),
                };
                targets.push((equation, expression));
            }
            return Ok(Some(ProofAction::Eliminate {
                goal,
                args,
                induction,
                targets,
            }));
        } else if kind == &parser_kind(&["Tactic", "funInduction"])
            || kind == &parser_kind(&["Tactic", "funCases"])
        {
            let cases = kind == &parser_kind(&["Tactic", "funCases"]);
            self.fun_ind_proof_goal(proof, goal, args, cases)?;
        } else if kind == &parser_kind(&["Tactic", "simpAll"])
            || kind == &parser_kind(&["Tactic", "simpAllAutoUnfold"])
        {
            if kind == &parser_kind(&["Tactic", "simpAllAutoUnfold"]) {
                self.require_declared_tactic(&["Lean", "Parser", "Tactic", "simpAllAutoUnfold"])?;
                if self.simp_trace_enabled() {
                    return Err(error(TacticError::SimpTraceUnsupported(
                        "`simp_all!` with `trace.Meta.Tactic.simp.*`",
                    )));
                }
            }
            let trace_enabled =
                kind == &parser_kind(&["Tactic", "simpAll"]) && self.simp_trace_enabled();
            let lint_enabled = kind == &parser_kind(&["Tactic", "simpAll"])
                && self.should_lint_unused_simp_args(instruction, args);
            let snapshot = (trace_enabled || lint_enabled)
                .then(|| (self.rewrite_trial(), proof.work.len(), goal.clone()));
            let result = self.simplify_all_proof_goal(proof, goal, args);
            match result {
                Ok(()) => {
                    if let Some((initial, before, original_goal)) = snapshot {
                        if trace_enabled {
                            let lint_initial = lint_enabled.then(|| initial.clone());
                            self.record_simp_trace_for_call(
                                initial,
                                &original_goal,
                                &proof.work[before..],
                                instruction,
                                args,
                                true,
                                false,
                                false,
                            )?;
                            if let Some(lint_initial) = lint_initial {
                                self.record_unused_simp_args(
                                    lint_initial,
                                    &original_goal,
                                    &proof.work[before..],
                                    instruction,
                                    args,
                                    true,
                                );
                            }
                        } else if lint_enabled {
                            self.record_unused_simp_args(
                                initial,
                                &original_goal,
                                &proof.work[before..],
                                instruction,
                                args,
                                true,
                            );
                        }
                    }
                }
                Err(err) => {
                    if trace_enabled
                        && let Some((initial, before, original_goal)) = snapshot
                        && matches!(
                            &err,
                            NatDefinitionElabError::Inference(SourceInferenceError::Tactic(
                                TacticError::SimplificationNoProgress
                                    | TacticError::DefinitionalSimplificationNoProgress
                            ))
                        )
                    {
                        self.record_simp_trace_for_call(
                            initial,
                            &original_goal,
                            &proof.work[before..],
                            instruction,
                            args,
                            true,
                            false,
                            true,
                        )?;
                    }
                    return Err(err);
                }
            }
        } else if kind == &parser_kind(&["Tactic", "dsimp"])
            || kind == &parser_kind(&["Tactic", "dsimpAutoUnfold"])
        {
            if kind == &parser_kind(&["Tactic", "dsimpAutoUnfold"]) {
                self.require_declared_tactic(&["Lean", "Parser", "Tactic", "dsimpAutoUnfold"])?;
                if self.simp_trace_enabled() {
                    return Err(error(TacticError::SimpTraceUnsupported(
                        "`dsimp!` with `trace.Meta.Tactic.simp.*`",
                    )));
                }
            }
            let trace_enabled =
                kind == &parser_kind(&["Tactic", "dsimp"]) && self.simp_trace_enabled();
            let snapshot =
                trace_enabled.then(|| (self.rewrite_trial(), proof.work.len(), goal.clone()));
            let result = self.dsimplify_proof_goal(proof, goal, args);
            match result {
                Ok(()) => {
                    if let Some((initial, before, original_goal)) = snapshot {
                        self.record_simp_trace_for_call(
                            initial,
                            &original_goal,
                            &proof.work[before..],
                            instruction,
                            args,
                            false,
                            true,
                            false,
                        )?;
                    }
                }
                Err(err) => {
                    if trace_enabled
                        && let Some((initial, before, original_goal)) = snapshot
                        && matches!(
                            &err,
                            NatDefinitionElabError::Inference(SourceInferenceError::Tactic(
                                TacticError::SimplificationNoProgress
                                    | TacticError::DefinitionalSimplificationNoProgress
                            ))
                        )
                    {
                        self.record_simp_trace_for_call(
                            initial,
                            &original_goal,
                            &proof.work[before..],
                            instruction,
                            args,
                            false,
                            true,
                            true,
                        )?;
                    }
                    return Err(err);
                }
            }
        } else if kind == &parser_kind(&["Tactic", "simp"])
            || kind == &parser_kind(&["Tactic", "simpAutoUnfold"])
            || kind == &parser_kind(&["Tactic", "pushCast"])
        {
            if kind == &parser_kind(&["Tactic", "simpAutoUnfold"]) {
                self.require_declared_tactic(&["Lean", "Parser", "Tactic", "simpAutoUnfold"])?;
                if self.simp_trace_enabled() {
                    return Err(error(TacticError::SimpTraceUnsupported(
                        "`simp!` with `trace.Meta.Tactic.simp.*`",
                    )));
                }
            } else if kind == &parser_kind(&["Tactic", "pushCast"]) {
                self.require_declared_tactic(&["Lean", "Parser", "Tactic", "pushCast"])?;
            }
            let trace_enabled =
                kind == &parser_kind(&["Tactic", "simp"]) && self.simp_trace_enabled();
            let lint_enabled = kind == &parser_kind(&["Tactic", "simp"])
                && self.should_lint_unused_simp_args(instruction, args);
            let snapshot = (trace_enabled || lint_enabled)
                .then(|| (self.rewrite_trial(), proof.work.len(), goal.clone()));
            let result = self.simplify_proof_goal(proof, goal, args);
            match result {
                Ok(()) => {
                    if let Some((initial, before, original_goal)) = snapshot {
                        if trace_enabled {
                            let lint_initial = lint_enabled.then(|| initial.clone());
                            self.record_simp_trace_for_call(
                                initial,
                                &original_goal,
                                &proof.work[before..],
                                instruction,
                                args,
                                false,
                                false,
                                false,
                            )?;
                            if let Some(lint_initial) = lint_initial {
                                self.record_unused_simp_args(
                                    lint_initial,
                                    &original_goal,
                                    &proof.work[before..],
                                    instruction,
                                    args,
                                    false,
                                );
                            }
                        } else if lint_enabled {
                            self.record_unused_simp_args(
                                initial,
                                &original_goal,
                                &proof.work[before..],
                                instruction,
                                args,
                                false,
                            );
                        }
                    }
                }
                Err(err) => {
                    if trace_enabled
                        && let Some((initial, before, original_goal)) = snapshot
                        && matches!(
                            &err,
                            NatDefinitionElabError::Inference(SourceInferenceError::Tactic(
                                TacticError::SimplificationNoProgress
                                    | TacticError::DefinitionalSimplificationNoProgress
                            ))
                        )
                    {
                        self.record_simp_trace_for_call(
                            initial,
                            &original_goal,
                            &proof.work[before..],
                            instruction,
                            args,
                            false,
                            false,
                            true,
                        )?;
                    }
                    return Err(err);
                }
            }
        } else if kind == &parser_kind(&["Tactic", "simpTrace"])
            || kind == &parser_kind(&["Tactic", "simpAllTrace"])
            || kind == &parser_kind(&["Tactic", "dsimpTrace"])
        {
            self.simp_trace_proof_goal(proof, goal, kind, args)?;
        } else if kind == &parser_kind(&["Tactic", "simpa"])
            || kind == &parser_kind(&["Tactic", "simpaUsingBang"])
            || kind == &parser_kind(&["Tactic", "tacticSimpa!_"])
        {
            if self.simp_trace_enabled() {
                return Err(error(TacticError::SimpTraceUnsupported(
                    "`simpa` with `trace.Meta.Tactic.simp.*`",
                )));
            }
            let bang = kind == &parser_kind(&["Tactic", "tacticSimpa!_"]);
            let using_bang = kind == &parser_kind(&["Tactic", "simpaUsingBang"]);
            let (keyword, rest) = match (bang, args.as_slice()) {
                (false, [keyword, _, _, rest]) => (keyword, rest),
                (true, [keyword, rest]) => {
                    self.require_declared_tactic(&["Lean", "Parser", "Tactic", "tacticSimpa!_"])?;
                    (keyword, rest)
                }
                _ => return Err(error(TacticError::MalformedScript)),
            };
            expect_atom(
                keyword,
                if bang { "simpa!" } else { "simpa" },
                "simplifying completion",
            )?;
            if using_bang {
                let rest = expect_node(
                    rest,
                    &parser_kind(&["Tactic", "simpaUsingBangArgsRest"]),
                    6,
                    "simpa arguments",
                )?;
                expect_atom(&rest[4], "using!", "simpa evidence keyword")?;
                let using = &rest[5];
                if let Some(goal) = self.simpa_simplify_goal(proof, goal, args)? {
                    return Ok(Some(ProofAction::Simpa { goal, args, using }));
                }
            } else {
                let rest = expect_node(
                    rest,
                    &parser_kind(&["Tactic", "simpaArgsRest"]),
                    5,
                    "simpa arguments",
                )?;
                let using = &rest[4];
                match expect_null_args(using, "optional simpa evidence")? {
                    [] => {
                        let tactic_start = self.postponed_tactics.len();
                        self.simpa_proof_term(proof, goal, args, None, tactic_start)?
                    }
                    [keyword, using] => {
                        expect_atom(keyword, "using", "simpa evidence keyword")?;
                        // Mirror `Lean/Elab/Tactic/Simpa.lean:82-97`: simplify the goal FIRST;
                        // if `simp` already closes it, finish without elaborating `using`.
                        if let Some(goal) = self.simpa_simplify_goal(proof, goal, args)? {
                            return Ok(Some(ProofAction::Simpa { goal, args, using }));
                        }
                    }
                    _ => return Err(error(TacticError::MalformedScript)),
                }
            }
        } else if kind == &parser_kind(&["Tactic", "unfold"]) {
            self.unfold_proof_goal(proof, goal, args)?;
        } else if kind == &parser_kind(&["Tactic", "delta"]) {
            self.delta_proof_goal(proof, goal, args)?;
        } else if kind == &parser_kind(&["Tactic", "rwa"])
            || kind == &parser_kind(&["Tactic", "rwaAt"])
            || kind == &parser_kind(&["Tactic", "tacticRwa__"])
            || kind == &parser_kind(&["Tactic", "rwaAtLegacyLocation"])
        {
            let at = kind == &parser_kind(&["Tactic", "rwaAt"]);
            self.rewrite_and_close(proof, goal, args, at)?;
        } else if kind == &parser_kind(&["Tactic", "tacticRw_mod_cast___"]) {
            self.rw_mod_cast_proof_goal(proof, goal, args)?;
        } else if kind == &parser_kind(&["Tactic", "rwSeq"])
            || kind == &parser_kind(&["Tactic", "rewriteSeq"])
        {
            let close = kind == &parser_kind(&["Tactic", "rwSeq"]);
            if !self.rewrite_at_locations(proof, &goal, args, close)? {
                let rules = self.rewrite_rules(args, close)?;
                proof.work.push(Work::Rewrite(goal, rules, close));
            }
        } else if kind == &parser_kind(&["Tactic", "intro"]) {
            let [keyword, names] = args.as_slice() else {
                return Err(error(TacticError::MalformedScript));
            };
            expect_atom(keyword, "intro", "intro keyword")?;
            let names = expect_null_args(names, "intro names")?;
            self.intro_proof_patterns(proof, goal, names)?;
        } else if kind == &parser_kind(&["Tactic", "introMatch"]) {
            self.intro_match_proof_goal(proof, goal, args)?;
        } else if kind == &parser_kind(&["Tactic", "intros"]) {
            let [keyword, names] = args.as_slice() else {
                return Err(error(TacticError::MalformedScript));
            };
            expect_atom(keyword, "intros", "intros keyword")?;
            let names = expect_null_args(names, "intros names")?;
            self.intros_proof_goal(proof, goal, names)?;
        } else if kind == &parser_kind(&["Tactic", "renameI"]) {
            let [keyword, names] = args.as_slice() else {
                return Err(error(TacticError::MalformedScript));
            };
            expect_atom(keyword, "rename_i", "rename_i keyword")?;
            self.require_declared_tactic(&["Lean", "Parser", "Tactic", "renameI"])?;
            let names = expect_null_args(names, "renamed hypotheses")?;
            if names.is_empty() {
                return Err(error(TacticError::MalformedScript));
            }
            let goal = self.renamed_proof_goal(proof, goal, names)?;
            proof.work.push(Work::Goal(goal));
        } else if kind == &parser_kind(&["Tactic", "rename"]) {
            let goal = self.rename_proof_goal(proof, goal, args)?;
            proof.work.push(Work::Goal(goal));
        } else if kind == &parser_kind(&["Tactic", "match"]) {
            self.match_proof_goal(proof, goal, args)?;
        } else if kind == &parser_kind(&["Tactic", "letrec"]) {
            self.let_rec_proof_goal(proof, goal, args)?;
        } else if kind == &parser_kind(&["Tactic", "tacticAnd_intros"]) {
            self.and_intros_proof_goal(proof, goal, args)?;
        } else if kind == &parser_kind(&["Tactic", "tacticExists_,,"]) {
            self.exists_proof_goal(proof, goal, args)?;
        } else if kind == &parser_kind(&["Tactic", "tacticBv_omega"]) {
            let [keyword] = args.as_slice() else {
                return Err(error(TacticError::MalformedScript));
            };
            expect_atom(keyword, "bv_omega", "bitvector omega tactic")?;
            self.require_declared_tactic(&["Lean", "Parser", "Tactic", "tacticBv_omega"])?;
            let body = self.proof_instructions(control::expansions::bv_omega())?;
            proof.work.push(Work::Goal(goal));
            self.start_macro_scope(proof, body)?;
        } else if let Some((word, expansion)) = self.index_macro_expansion(kind)? {
            let [keyword] = args.as_slice() else {
                return Err(error(TacticError::MalformedScript));
            };
            expect_atom(keyword, word, "index bound tactic")?;
            let body = self.proof_instructions(expansion)?;
            proof.work.push(Work::Goal(goal));
            self.start_macro_scope(proof, body)?;
        } else if let Some((word, expansion)) = self.wf_macro_expansion(kind, &goal)? {
            let [keyword] = args.as_slice() else {
                return Err(error(TacticError::MalformedScript));
            };
            expect_atom(keyword, word, "well-founded recursion tactic")?;
            if word != "decreasing_tactic" || !self.try_direct_decreasing_proof(&goal)? {
                let body = self.proof_instructions(expansion)?;
                proof.work.push(Work::Goal(goal));
                self.start_macro_scope(proof, body)?;
            }
        } else if kind == &parser_kind(&["Tactic", "clear"]) {
            self.clear_proof_locals(proof, goal, args)?;
        } else if kind == &parser_kind(&["Tactic", "tacticNext_=>_"]) {
            // `macro "next " args:(ppSpace binderIdent)* " => " tac:tacticSeq : tactic` is
            // `case _ args* => tac` (vendored src/Init/Tactics.lean): the main goal, its
            // inaccessible hypotheses renamed and its tag cleared, must be closed by `tac`
            // (`evalCase`, vendored src/Lean/Elab/Tactic/BuiltinTactic.lean), as `·` does.
            let [keyword, names, arrow, body] = args.as_slice() else {
                return Err(error(TacticError::MalformedScript));
            };
            expect_atom(keyword, "next", "next keyword")?;
            expect_atom(arrow, "=>", "next arrow")?;
            self.require_declared_tactic(&["Lean", "Parser", "Tactic", "tacticNext_=>_"])?;
            let names = expect_null_args(names, "next names")?;
            let goal = self.renamed_proof_goal(proof, goal, names)?;
            self.goal_tags.remove(&goal.id);
            self.start_goal_control(proof, goal, body, control::Mode::Solve)?;
        } else if kind == &parser_kind(&["Tactic", "case"])
            || kind == &parser_kind(&["Tactic", "case'"])
        {
            // Each tag selects and renames its own goal when its turn begins. `case`
            // closes each selected goal; `case'` accumulates the remaining goals, keeping
            // their order and restoring the selected tag when a run leaves one goal.
            // See `evalCase` / `evalCase'` in Lean/Elab/Tactic/BuiltinTactic.lean.
            let prime = kind == &parser_kind(&["Tactic", "case'"]);
            let word = if prime { "case'" } else { "case" };
            let [keyword, cases, arrow, body] = args.as_slice() else {
                return Err(error(TacticError::MalformedScript));
            };
            expect_atom(keyword, word, "case keyword")?;
            expect_atom(arrow, "=>", "case arrow")?;
            self.require_declared_tactic(&["Lean", "Parser", "Tactic", word])?;
            self.start_case_control(proof, goal, cases, body, prime)?;
        } else if kind == &parser_kind(&["Tactic", "rotateLeft"])
            || kind == &parser_kind(&["Tactic", "rotateRight"])
        {
            // `"rotate_left" (ppSpace num)?` (`evalRotateLeft`, vendored
            // src/Lean/Elab/Tactic/BuiltinTactic.lean): the goal list rotated by `n`, 1 by
            // default (`List.rotateLeft`, `List.rotateRight`).
            let left = kind == &parser_kind(&["Tactic", "rotateLeft"]);
            let [keyword, count] = args.as_slice() else {
                return Err(error(TacticError::MalformedScript));
            };
            expect_atom(
                keyword,
                if left { "rotate_left" } else { "rotate_right" },
                "rotation keyword",
            )?;
            self.require_declared_tactic(&[
                "Lean",
                "Parser",
                "Tactic",
                if left { "rotateLeft" } else { "rotateRight" },
            ])?;
            let count = match expect_null_args(count, "rotation count")? {
                [] => 1,
                [number] => {
                    let [Syntax::Atom { val, .. }] = expect_node(
                        number,
                        &Name::str(Name::anonymous(), "num"),
                        1,
                        "rotation count",
                    )?
                    else {
                        return Err(error(TacticError::MalformedScript));
                    };
                    val.parse::<usize>()
                        .map_err(|_| error(TacticError::UnsupportedTactic(kind.clone())))?
                }
                _ => return Err(error(TacticError::MalformedScript)),
            };
            let goal = self.reorder_visible_goals(proof, goal, kind, |_, mut goals| {
                let length = goals.len();
                if length > 1 {
                    let shift = count % length;
                    if left {
                        goals.rotate_left(shift);
                    } else {
                        goals.rotate_right(shift);
                    }
                }
                Ok(goals)
            })?;
            proof.work.push(Work::Goal(goal));
        } else if kind == &parser_kind(&["Tactic", "revert"]) {
            self.revert_proof_locals(proof, goal, args)?;
        } else if kind == &parser_kind(&["Tactic", "generalize"]) {
            let [keyword, arguments, location] = args.as_slice() else {
                return Err(error(TacticError::MalformedScript));
            };
            expect_atom(keyword, "generalize", "generalize keyword")?;
            let mut parsed = Vec::new();
            for argument in rcases::separated(arguments, ",")? {
                self.tick()?;
                let [
                    witness,
                    expression,
                    equality,
                    Syntax::Ident { val: name, .. },
                ] = expect_node(
                    argument,
                    &parser_kind(&["Tactic", "generalizeArg"]),
                    4,
                    "generalize argument",
                )?
                else {
                    return Err(error(TacticError::MalformedScript));
                };
                expect_atom(equality, "=", "generalize equality")?;
                let equation = match expect_null_args(witness, "generalize witness")? {
                    [] => None,
                    [Syntax::Ident { val, .. }, colon] => {
                        expect_atom(colon, ":", "generalize witness colon")?;
                        Some(val.clone())
                    }
                    _ => return Err(error(TacticError::MalformedScript)),
                };
                parsed.push((name.clone(), equation, expression));
            }
            if parsed.is_empty() {
                return Err(error(TacticError::MalformedScript));
            }
            let hypotheses = self.generalization_locations(location)?;
            return Ok(Some(ProofAction::Generalize {
                goal,
                arguments: parsed,
                hypotheses,
            }));
        } else if kind == &parser_kind(&["Tactic", "change"]) {
            let [keyword, target, location] = args.as_slice() else {
                return Err(error(TacticError::MalformedScript));
            };
            expect_atom(keyword, "change", "target replacement tactic")?;
            let locations = self.rewrite_locations(location)?;
            return Ok(Some(ProofAction::Change {
                goal,
                target,
                locations,
            }));
        } else if kind == &parser_kind(&["Tactic", "show"]) {
            // `syntax (name := «show») "show " term : tactic` (`Init/Tactics.lean`): the first
            // goal whose target unifies with the term becomes the main goal, its target
            // replaced by it (`Lean/Elab/Tactic/Show.lean`). Only the main goal is tried here;
            // a later goal the pin would select is refused, never changed.
            let [keyword, target] = args.as_slice() else {
                return Err(error(TacticError::MalformedScript));
            };
            expect_atom(keyword, "show", "show tactic")?;
            let syntax = Name::from_components(["Lean", "Parser", "Tactic", "show"]);
            if !self.txn.env.contains(&syntax) {
                return Err(failure(SourceInferenceError::UnknownConstant(syntax)));
            }
            return Ok(Some(ProofAction::Change {
                goal,
                target,
                locations: None,
            }));
        } else if let Some(tactic) = relations::classify(kind) {
            self.relation_proof_goal(proof, goal, tactic, args)?;
        } else if kind == &parser_kind(&["Tactic", "tacticSorry"])
            || kind == &parser_kind(&["Tactic", "tacticAdmit"])
        {
            // `macro "sorry" : tactic => `(tactic| exact sorry)` (`Init/Tactics.lean:459`),
            // and `macro "admit" : tactic => `(tactic| sorry)` beside it. A world whose
            // imports do not reach `Init.Tactics` lacks the macro, and the pin reads the
            // word there as an unexpected token.
            let admit = kind == &parser_kind(&["Tactic", "tacticAdmit"]);
            let [keyword] = args.as_slice() else {
                return Err(error(TacticError::MalformedScript));
            };
            expect_atom(
                keyword,
                if admit { "admit" } else { "sorry" },
                "sorry tactic",
            )?;
            let macro_syntax = Name::from_components([
                "Lean",
                "Parser",
                "Tactic",
                if admit { "tacticAdmit" } else { "tacticSorry" },
            ]);
            if !self.txn.env.contains(&macro_syntax) {
                return Err(failure(SourceInferenceError::UnknownConstant(macro_syntax)));
            }
            let sorry = self.labeled_sorry(instruction, goal.target.clone(), false)?;
            self.close_proof_goal(goal, sorry.value)?;
        } else if kind == &parser_kind(&["Tactic", "tacticRfl"]) {
            let [keyword] = args.as_slice() else {
                return Err(error(TacticError::MalformedScript));
            };
            expect_atom(keyword, "rfl", "reflexivity tactic")?;
            self.rfl_proof_goal(goal)?;
        } else if kind == &parser_kind(&["Tactic", "acRfl"]) {
            let [keyword] = args.as_slice() else {
                return Err(error(TacticError::MalformedScript));
            };
            expect_atom(keyword, "ac_rfl", "associative normalization tactic")?;
            self.ac_reflexivity(goal)?;
        } else if kind == &parser_kind(&["Tactic", "acNf0"])
            || kind == &parser_kind(&["Tactic", "tacticAc_nf_"])
        {
            self.ac_normalize_proof_goal(
                proof,
                goal,
                args,
                kind == &parser_kind(&["Tactic", "tacticAc_nf_"]),
            )?;
        } else if kind == &parser_kind(&["Tactic", "eqRefl"])
            || kind == &parser_kind(&["Tactic", "applyRfl"])
        {
            let [keyword] = args.as_slice() else {
                return Err(error(TacticError::MalformedScript));
            };
            let approximate = kind == &parser_kind(&["Tactic", "applyRfl"]);
            expect_atom(
                keyword,
                if approximate { "apply_rfl" } else { "eq_refl" },
                "primitive reflexivity tactic",
            )?;
            if approximate {
                self.apply_rfl_proof_goal(goal)?;
            } else {
                self.eq_refl_proof_goal(goal, false)?;
            }
        } else if kind == &parser_kind(&["Tactic", "tacticTrivial"]) {
            let [keyword] = args.as_slice() else {
                return Err(error(TacticError::MalformedScript));
            };
            expect_atom(keyword, "trivial", "trivial tactic")?;
            self.trivial_proof_goal(goal)?;
        } else if kind == &parser_kind(&["Tactic", "tacticNorm_cast__"]) {
            self.norm_cast_proof_goal(proof, goal, args)?;
        } else if kind == &Name::from_components(["Lean", "calcTactic"]) {
            // The tactic's steps are read as the term's (`start_calculation`).
            return Ok(Some(ProofAction::Term {
                syntax: instruction,
                goal,
                apply: false,
            }));
        } else if kind == &parser_kind(&["Tactic", "split"]) {
            self.split_proof_goal(proof, goal, args)?;
        } else if kind == &parser_kind(&["Tactic", "grind"]) {
            self.grind_proof_goal(goal, args)?;
        } else if kind == &parser_kind(&["Tactic", "omega"]) {
            let [keyword, config] = args.as_slice() else {
                return Err(error(TacticError::MalformedScript));
            };
            expect_atom(keyword, "omega", "linear arithmetic tactic")?;
            expect_default_config(config, "omega configuration")?;
            self.omega_proof_goal(goal)?;
        } else if kind == &parser_kind(&["Tactic", "bvDecide"]) {
            match args.as_slice() {
                [keyword] => {
                    expect_atom(keyword, "bv_decide", "bitvector decision tactic")?;
                }
                [keyword, config] | [keyword, config, _] => {
                    expect_atom(keyword, "bv_decide", "bitvector decision tactic")?;
                    expect_default_config(config, "bv_decide configuration")?;
                }
                _ => return Err(error(TacticError::MalformedScript)),
            }
            self.bv_decide_proof_goal(proof, goal)?;
        } else if kind == &parser_kind(&["Tactic", "normNum"])
            || kind == &Name::from_components(["Mathlib", "Tactic", "NormNum", "normNum"])
            || kind == &Name::from_components(["tacticNorm_num"])
        {
            match args.as_slice() {
                [keyword] => {
                    expect_atom(keyword, "norm_num", "numeric normalization tactic")?;
                }
                [keyword, config] => {
                    expect_atom(keyword, "norm_num", "numeric normalization tactic")?;
                    expect_default_config(config, "norm_num configuration")?;
                }
                [keyword, ..] => {
                    expect_atom(keyword, "norm_num", "numeric normalization tactic")?;
                }
                _ => return Err(error(TacticError::MalformedScript)),
            }
            self.norm_num_proof_goal(goal)?;
        } else if kind == &parser_kind(&["Tactic", "solveByElim"]) {
            let selection = search::selection(self, args)?;
            self.solve_by_elim_selected_proof_state(proof, goal, &selection)?;
        } else if kind == &parser_kind(&["Tactic", "applyRules"])
            || kind == &parser_kind(&["Tactic", "applyAssumption"])
        {
            self.apply_rule_proof_goal(
                proof,
                goal,
                args,
                kind == &parser_kind(&["Tactic", "applyAssumption"]),
            )?;
        } else if kind == &parser_kind(&["Tactic", "assumption"]) {
            let [keyword] = args.as_slice() else {
                return Err(error(TacticError::MalformedScript));
            };
            expect_atom(keyword, "assumption", "assumption keyword")?;
            let value = self
                .assumption_tactic_match(&goal)?
                .ok_or_else(|| error(TacticError::NoMatchingAssumption))?;
            self.close_proof_goal(goal, value)?;
        } else {
            let apply = kind == &parser_kind(&["Tactic", "apply"]);
            if !apply && kind != &parser_kind(&["Tactic", "exact"]) {
                if proof.builtin_root(instruction) {
                    return Ok(Some(ProofAction::OwnedComplete(
                        imported_macros::TacticCompletion::NoElaborator,
                    )));
                }
                return Err(error(TacticError::UnsupportedTactic(kind.clone())));
            }
            let [keyword, term] = args.as_slice() else {
                return Err(error(TacticError::MalformedScript));
            };
            expect_atom(
                keyword,
                if apply { "apply" } else { "exact" },
                "tactic keyword",
            )?;
            return Ok(Some(ProofAction::Term {
                syntax: term,
                goal,
                apply,
            }));
        }
        Ok(None)
    }

    /// `get_elem_tactic`, which proves the bound in `xs[i]` and in the `by get_elem_tactic`
    /// defaults of `Array.set`, `Array.swap` and the rest, and the extensible tactic it calls.
    fn index_macro_expansion(
        &mut self,
        kind: &Name,
    ) -> Result<Option<(&'static str, &'static Syntax)>, NatDefinitionElabError> {
        if kind == &Name::from_components(["tacticGet_elem_tactic"]) {
            self.require_declared_tactic(&["tacticGet_elem_tactic"])?;
            return Ok(Some((
                "get_elem_tactic",
                control::expansions::get_elem_tactic(),
            )));
        }
        if kind == &Name::from_components(["tacticGet_elem_tactic_extensible"]) {
            self.require_declared_tactic(&["tacticGet_elem_tactic_extensible"])?;
            return Ok(Some((
                "get_elem_tactic_extensible",
                control::expansions::get_elem_tactic_extensible(),
            )));
        }
        Ok(None)
    }

    /// The well-founded recursion macros this engine expands as written (vendored
    /// src/Init/WFTactics.lean), with their keyword: `decreasing_tactic` as the default
    /// `decreasing_by` runs it, the rules of `decreasing_trivial` and of
    /// `decreasing_trivial_pre_omega`, and `simp_wf`, whose
    /// `try simp +unfoldPartialApp +zetaDelta [invImage, …]` is `try simp` on a target that
    /// mentions none of its seven definitions and no `let` variable. A target that does is
    /// refused, never simplified without them.
    fn wf_macro_expansion(
        &mut self,
        kind: &Name,
        goal: &ProofGoal,
    ) -> Result<Option<(&'static str, &'static Syntax)>, NatDefinitionElabError> {
        let root = |text: &str| Name::from_components([text]);
        if kind == &root("tacticDecreasing_tactic") {
            self.require_declared_tactic(&["tacticDecreasing_tactic"])?;
            return Ok(Some((
                "decreasing_tactic",
                recursion::decreasing_tactic_expansion(),
            )));
        }
        if kind == &root("tacticDecreasing_trivial") {
            self.require_declared_tactic(&["tacticDecreasing_trivial"])?;
            return Ok(Some((
                "decreasing_trivial",
                control::expansions::decreasing_trivial(),
            )));
        }
        if kind == &root("tacticDecreasing_trivial_pre_omega") {
            self.require_declared_tactic(&["tacticDecreasing_trivial_pre_omega"])?;
            return Ok(Some((
                "decreasing_trivial_pre_omega",
                control::expansions::decreasing_trivial_pre_omega(),
            )));
        }
        if kind != &root("tacticSimp_wf") {
            return Ok(None);
        }
        self.require_declared_tactic(&["tacticSimp_wf"])?;
        let unfolded: Vec<Name> = [
            "invImage",
            "InvImage",
            "Prod.lex",
            "sizeOfWFRel",
            "measure",
            "Nat.lt_wfRel",
            "WellFoundedRelation.rel",
        ]
        .into_iter()
        .map(|name| Name::from_components(name.split('.')))
        .collect();
        let target = self.instantiate(&goal.target)?;
        let mut pending = vec![target];
        let mut seen = std::collections::HashSet::new();
        while let Some(expr) = pending.pop() {
            self.tick()?;
            if !seen.insert(expr.allocation_identity()) {
                continue;
            }
            match expr.node() {
                ExprNode::Const { name, .. } if unfolded.contains(name) => {
                    return Err(error(TacticError::UnsupportedTactic(kind.clone())));
                }
                ExprNode::FVar { id }
                    if goal
                        .lctx
                        .find(id)
                        .is_some_and(|local| local.value.is_some()) =>
                {
                    return Err(error(TacticError::UnsupportedTactic(kind.clone())));
                }
                ExprNode::App { f, a } => pending.extend([f.clone(), a.clone()]),
                ExprNode::Lam {
                    binder_type, body, ..
                }
                | ExprNode::ForallE {
                    binder_type, body, ..
                } => pending.extend([binder_type.clone(), body.clone()]),
                ExprNode::LetE {
                    type_, value, body, ..
                } => pending.extend([type_.clone(), value.clone(), body.clone()]),
                ExprNode::MData { expr, .. } | ExprNode::Proj { expr, .. } => {
                    pending.push(expr.clone())
                }
                _ => {}
            }
        }
        Ok(Some(("simp_wf", control::expansions::try_simp())))
    }

    /// Introduce only a completed local value. The declaration is not in scope
    /// during its own proof. Have hypotheses stay opaque during elaboration;
    /// let declarations are unfoldable. Both retain checked let bindings in the
    /// final term, including unused values and their written type annotations.
    pub(super) fn bind_proof_value(
        &mut self,
        proof: &mut ProofState<'_>,
        mut goal: ProofGoal,
        binding: LocalBinding,
        value: Typed,
    ) -> Result<(), NatDefinitionElabError> {
        self.txn.lctx = goal.lctx.clone();
        let value = self.completed_local_value(value)?;
        self.add_proof_local(&mut goal, binding.name, value, binding.opaque, None)?;
        // `refine_lift have …; ?_` (vendored src/Init/Tactics.lean:892,930): the continuation.
        goal.no_implicit_lambda = true;
        match binding.replaces {
            Some(replaced) => self.try_clear_proof_local(proof, goal, replaced),
            None => {
                proof.work.push(Work::Goal(goal));
                Ok(())
            }
        }
    }

    /// `specialize e` (`evalSpecialize`, vendored src/Lean/Elab/Tactic/ElabTerm.lean): `e`'s
    /// head, under its lambdas, must be a local hypothesis `h`. `MVarId.replace` (vendored
    /// src/Lean/Meta/Tactic/Replace.lean) adds `h : type of e`, head-beta reduced, right after
    /// the old `h` or after the latest local that type reads, then clears the old `h` unless
    /// something still reads it.
    pub(in crate::source) fn specialize_proof_term(
        &mut self,
        proof: &mut ProofState<'_>,
        mut goal: ProofGoal,
        term: Typed,
    ) -> Result<(), NatDefinitionElabError> {
        self.txn.lctx = goal.lctx.clone();
        let value = self.completed_local_value(term)?;
        let mut head = &value.value;
        while let ExprNode::Lam { body, .. } = head.node() {
            head = body;
        }
        while let ExprNode::App { f, .. } = head.node() {
            head = f;
        }
        let ExprNode::FVar { id } = head.node() else {
            return Err(error(TacticError::SpecializeRequiresLocal));
        };
        let Some(position) = goal.lctx.decls().iter().position(|local| &local.id == id) else {
            return Err(error(TacticError::SpecializeRequiresLocal));
        };
        let replaced = goal.lctx.decls()[position].clone();
        if self.is_matrix_hypothesis(&replaced) {
            return Err(error(TacticError::SpecializeRequiresLocal));
        }
        let type_ = self.head_beta(value.type_)?;
        let reads = self.elimination_reads(&type_)?;
        let after = goal
            .lctx
            .decls()
            .iter()
            .enumerate()
            .filter(|(_, local)| reads.contains(&local.id))
            .map(|(index, _)| index)
            .fold(position, usize::max);
        let value = Typed {
            value: value.value,
            type_,
        };
        self.add_proof_local(&mut goal, replaced.user_name, value, true, Some(after))?;
        self.try_clear_proof_local(proof, goal, replaced.id)
    }

    /// The pin elaborates a tactic `have`/`let` value with `Tactic.elabTerm`,
    /// whose `synthesizeSyntheticMVars (postpone := .no)` applies default
    /// instances and refuses what stays unsynthesized (`have h : String := 1`
    /// fails there, so `first`/`repeat` move on instead of binding it).
    fn completed_local_value(&mut self, value: Typed) -> Result<Typed, NatDefinitionElabError> {
        self.resolve_instances_with_defaults()?;
        self.resume_postponed_eliminators(false)?;
        self.flush(false)?;
        if self.resume_postponed_tactics_from(0, false)? {
            self.resolve_instances_with_defaults()?;
            self.flush(false)?;
        }
        let value = Typed {
            value: self.instantiate(&value.value)?,
            type_: self.instantiate(&value.type_)?,
        };
        // Expression holes only: universe variables may still be settled later.
        // Active well-founded recursion obligations in the value are discharged by
        // `decreasing_by` after the body completes, never prematurely refused here.
        let mut value_holes = self.txn.mvars.collect_mvars(&value.value);
        if let Some(wf) = &self.well_founded {
            wf.remove_transports(&mut value_holes);
        }
        let mut holes = value_holes;
        holes.extend(self.txn.mvars.collect_mvars(&value.type_));
        if !holes.is_empty() {
            return Err(failure(SourceInferenceError::UnresolvedHoles {
                count: holes.len(),
            }));
        }
        Ok(value)
    }

    /// Add a completed local to `goal`: at the end of its context, or right after the local at
    /// position `after`. Its value stays in the final term either way.
    fn add_proof_local(
        &mut self,
        goal: &mut ProofGoal,
        name: Name,
        value: Typed,
        opaque: bool,
        after: Option<usize>,
    ) -> Result<(), NatDefinitionElabError> {
        let id = FVarId(self.fresh_name()?);
        let add = |context: &mut LocalContext| {
            if opaque {
                context.add_param(
                    id.clone(),
                    name.clone(),
                    value.type_.clone(),
                    BinderInfo::Default,
                );
            } else {
                context.add_let(
                    id.clone(),
                    name.clone(),
                    value.type_.clone(),
                    value.value.clone(),
                );
            }
        };
        let context = match after {
            None => {
                let mut context = self.txn.lctx.clone();
                add(&mut context);
                context
            }
            Some(after) => {
                let mut context = LocalContext::new();
                for (index, local) in self.txn.lctx.clone().decls().iter().enumerate() {
                    self.tick()?;
                    eliminate::add_local(&mut context, local);
                    if index == after {
                        add(&mut context);
                    }
                }
                context
            }
        };
        let mut local = context.find(&id).expect("added local").clone();
        local.value = Some(value.value.clone());
        self.txn.lctx = context;
        goal.introduced.push(local);
        goal.lctx = self.txn.lctx.clone();
        Ok(())
    }

    /// `Expr.headBeta`: `(fun x => b) a …` reduced at the head until it is no such redex.
    pub(in crate::source) fn head_beta(
        &mut self,
        mut expr: Expr,
    ) -> Result<Expr, NatDefinitionElabError> {
        loop {
            self.tick()?;
            let mut arguments = Vec::new();
            let mut head = expr.clone();
            while let ExprNode::App { f, a } = head.node() {
                let (f, a) = (f.clone(), a.clone());
                arguments.push(a);
                head = f;
            }
            let ExprNode::Lam { body, .. } = head.node() else {
                return Ok(expr);
            };
            let Some(argument) = arguments.pop() else {
                return Ok(expr);
            };
            let reduced = self.substitute(body, &argument)?;
            expr = arguments.into_iter().rev().fold(reduced, Expr::app);
        }
    }

    /// `isDefEqApply` (vendored `Lean/Meta/Tactic/Apply.lean:160-164`): `apply` compares the
    /// conclusion with the target under `approxDefEq` (`ApplyConfig.approx`, on by default), so
    /// a hole applied to locals of its own context is a quasi-pattern there. Equations the
    /// surrounding term left pending are flushed first, under the term's own configuration.
    fn apply_conclusion_matches(
        &mut self,
        conclusion: &Expr,
        target: &Expr,
        budget: UnificationBudget,
        instance_start: usize,
    ) -> Result<bool, NatDefinitionElabError> {
        self.flush(false)?;
        // At the pin (`Lean/Meta/Tactic/Apply.lean`), `forallMetaTelescopeReducing`
        // introduces `[inst : C ...]` holes as assignable `MetavarKind.synthetic`,
        // so `isDefEq` can unify them with instances already in the goal (e.g.
        // `apply bind_congr` matching `Bind.bind ?m ?inst` -> `?inst := instM`
        // -> `Bind ?m =?= Bind m` -> `?m := m`) before `synthInstances` runs.
        let mut flipped = Vec::new();
        for id in &self.instance_goals[instance_start..] {
            if !self.txn.mvars.is_assigned(id)
                && self
                    .txn
                    .mvars
                    .get_decl(id)
                    .is_some_and(|decl| decl.kind == MetavarKind::SyntheticOpaque)
            {
                self.txn
                    .mvars
                    .set_kind(id, MetavarKind::Synthetic)
                    .map_err(|e| {
                        failure(SourceInferenceError::Unification(Box::new(
                            UnificationError::Metavariable(e),
                        )))
                    })?;
                flipped.push(id.clone());
            }
        }
        let saved = std::mem::replace(&mut self.txn.quasi_pattern_approx, true);
        let matched = self.proof_types_match_with_budget(conclusion, target, budget);
        self.txn.quasi_pattern_approx = saved;
        for id in &flipped {
            if self.txn.mvars.get_decl(id).is_some() {
                self.txn
                    .mvars
                    .set_kind(id, MetavarKind::SyntheticOpaque)
                    .map_err(|e| {
                        failure(SourceInferenceError::Unification(Box::new(
                            UnificationError::Metavariable(e),
                        )))
                    })?;
            }
        }
        matched
    }

    pub(super) fn apply_proof_term(
        &mut self,
        proof: &mut ProofState<'_>,
        goal: ProofGoal,
        term: Typed,
        instance_start: usize,
    ) -> Result<(), NatDefinitionElabError> {
        self.apply_proof_term_ordered(
            proof,
            goal,
            term,
            instance_start,
            ApplyGoalOrder::NonDependentFirst,
        )
    }

    /// Tactic `apply e` elaborated inside a refinement frame so synthetic proof
    /// holes (`?_`, `?name`) inside `e` become subgoals appended after `apply`'s
    /// own premise subgoals (`otherMVarIds`, vendored `Lean/Meta/Tactic/Apply.lean:228-233`).
    pub(super) fn apply_proof_term_with_refinement(
        &mut self,
        proof: &mut ProofState<'_>,
        goal: ProofGoal,
        term: Typed,
        instance_start: usize,
        refinement_depth: usize,
    ) -> Result<(), NatDefinitionElabError> {
        // Pop the refinement frame immediately so early `ApplyMismatch` errors
        // never leave a stale frame on `self.refinements`.
        let frame = self.pop_refinement_frame(refinement_depth)?;
        self.apply_proof_term_with_extra(
            proof,
            goal,
            term,
            instance_start,
            ApplyGoalOrder::NonDependentFirst,
            frame.holes,
            Some(frame.first_name),
            Some(frame.tactic_start),
        )
    }

    pub(super) fn apply_proof_term_ordered(
        &mut self,
        proof: &mut ProofState<'_>,
        goal: ProofGoal,
        term: Typed,
        instance_start: usize,
        order: ApplyGoalOrder,
    ) -> Result<(), NatDefinitionElabError> {
        self.apply_proof_term_with_extra(
            proof,
            goal,
            term,
            instance_start,
            order,
            Vec::new(),
            None,
            None,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn apply_proof_term_with_extra(
        &mut self,
        proof: &mut ProofState<'_>,
        goal: ProofGoal,
        mut term: Typed,
        instance_start: usize,
        order: ApplyGoalOrder,
        synthetic_holes: Vec<(Option<Name>, ProofGoal)>,
        other_first_name: Option<u64>,
        tactic_start: Option<usize>,
    ) -> Result<(), NatDefinitionElabError> {
        let applied_term = term.value.clone();
        let mut arguments = Vec::new();
        let mut binder_infos = Vec::new();
        // The pin's `MVarId.apply` tries only the argument counts from `numArgs` less the
        // target's own (`Lean/Meta/Tactic/Apply.lean`). So a conclusion that is still a `∀` is
        // never compared with a target whose head normal form is neither a `∀` nor headed by
        // a metavariable: no assignment makes such a target a `∀`. Each failed
        // `apply PSigma.Lex.right` of the default `decreasing_by` compared every `∀`-prefix of
        // the lemma with `x < x + 1`, unfolding the target each time.
        // The pin's `isDefEqApply` (`Lean/Meta/Tactic/Apply.lean:162-166`) runs
        // at ambient transparency (`Default`, unless narrowed by `with_reducible`
        // / `with_reducible_and_instances` / `with_unfolding_none`, or raised by
        // `with_unfolding_all`). Try `Abbreviations` first so named aliases stay
        // intact when they already match, then fall back to `Default` when the
        // ambient transparency permits it (e.g. `apply funext` on `StateM σ α`).
        let default_transparency = matches!(
            self.tactic_transparency,
            None | Some(
                UnificationTransparency::Default | UnificationTransparency::SafeDefinitions
            )
        ) || self
            .well_founded
            .as_ref()
            .is_some_and(|state| state.proving);
        let target = self.whnf(&goal.target)?;
        if self.apply_conclusion_has_distinct_head_at(&term.type_, &target, default_transparency)? {
            return Err(error(TacticError::ApplyMismatch));
        }
        let mut target_head = &target;
        while let ExprNode::App { f, .. } = target_head.node() {
            self.tick()?;
            target_head = f;
        }
        let rigid_target = !matches!(
            target_head.node(),
            ExprNode::ForallE { .. } | ExprNode::MVar { .. }
        );
        loop {
            self.tick()?;
            let mut budget = UnificationBudget::new(self.kernel);
            let premise_left =
                rigid_target && matches!(term.type_.node(), ExprNode::ForallE { .. });
            if !premise_left {
                if self.apply_conclusion_matches(
                    &term.type_,
                    &goal.target,
                    budget,
                    instance_start,
                )? {
                    break;
                }
                if default_transparency {
                    budget.transparency = UnificationTransparency::Default;
                    if self.apply_conclusion_matches(
                        &term.type_,
                        &goal.target,
                        budget,
                        instance_start,
                    )? {
                        break;
                    }
                }
            }
            term.type_ = self.whnf(&term.type_)?;
            let ExprNode::ForallE {
                binder_name,
                binder_type,
                body,
                binder_info,
                ..
            } = term.type_.node()
            else {
                return Err(error(TacticError::ApplyMismatch));
            };
            let domain = binder_type.clone();
            let body = body.clone();
            let tag = binder_name.clone();
            binder_infos.push(*binder_info);
            let argument = if *binder_info == BinderInfo::InstImplicit {
                self.instance_hole(domain)?
            } else {
                let (argument, subgoal) = self.proof_goal(domain.clone())?;
                self.register_pending_synth_hole(&argument, &domain)?;
                // Tags are kept whether or not traces are recorded: `case` selects by them.
                self.goal_tags.insert(subgoal.id.clone(), tag);
                arguments.push(subgoal);
                argument
            };
            term.value = Expr::app(term.value, argument.clone());
            term.type_ = self.substitute(&body, &argument)?;
        }
        self.resolve_instances(false)?;
        // Application must discharge its own instance arguments before it
        // commits. Ordinary fields remain goals, but an unavailable dictionary
        // makes this candidate inapplicable, including when its inputs are
        // still unknown. Surrounding terms may have older deferred instances.
        if self.instance_goals[instance_start..]
            .iter()
            .any(|id| !self.txn.mvars.is_assigned(id))
        {
            return Err(error(TacticError::ApplyMismatch));
        }
        if let Some(tactic_start) = tactic_start {
            if self.resume_postponed_tactics_from(tactic_start, false)? {
                self.resolve_instances(false)?;
                self.flush(false)?;
            }
            if self.resume_postponed_tactics_from(tactic_start, true)? {
                self.resolve_instances(false)?;
                self.flush(false)?;
            }
        }
        let parent = self
            .goal_tags
            .get(&goal.id)
            .cloned()
            .unwrap_or_else(Name::anonymous);
        // The pin's `appendParentTag` (Lean/Meta/Tactic/Apply.lean) reads only the new
        // goals unification left unassigned: a single one inherits the parent's tag, so
        // `apply Prod.Lex.right` on an untagged goal leaves no `case h`; otherwise, under
        // a tagged parent, each is suffixed. Instance holes are all assigned here (above).
        // The pin indexes the binder infos by position among the unassigned goals, not by
        // each goal's own binder; that is kept.
        let unassigned: Vec<MVarId> = arguments
            .iter()
            .filter(|subgoal| !self.txn.mvars.is_assigned(&subgoal.id))
            .map(|subgoal| subgoal.id.clone())
            .collect();
        if let [only] = unassigned.as_slice() {
            self.goal_tags.insert(only.clone(), parent);
        } else if !parent.is_anonymous() {
            for (index, id) in unassigned.iter().enumerate() {
                if binder_infos.get(index) == Some(&BinderInfo::InstImplicit) {
                    continue;
                }
                let child = self
                    .goal_tags
                    .get(id)
                    .cloned()
                    .unwrap_or_else(Name::anonymous);
                self.goal_tags
                    .insert(id.clone(), super::trace::append_tag(&parent, &child));
            }
        }
        let mut extra_goals = Vec::new();
        for (name, mut hole) in synthetic_holes {
            if self.txn.mvars.is_assigned(&hole.id)
                || arguments.iter().any(|subgoal| subgoal.id == hole.id)
            {
                continue;
            }
            hole.target = self.instantiate(&hole.target)?;
            if let Some(name) = name {
                self.goal_tags.insert(hole.id.clone(), name);
            }
            extra_goals.push(hole);
        }
        // Mirror `otherMVarIds ← getMVarsNoDelayed e` (`Lean/Meta/Tactic/Apply.lean:228-231`):
        // unassigned natural holes created inside `apply e`'s arguments (such as `_` in
        // `apply mod_lt _ (zero_lt_of_ne_zero _)`) become subgoals appended after `apply`'s
        // premise subgoals in deterministic declaration order.
        if let Some(first_name) = other_first_name {
            let applied = self.instantiate(&applied_term)?;
            let mut ids: Vec<_> = self.txn.mvars.collect_mvars(&applied).into_iter().collect();
            ids.sort_by(|left, right| left.0.cmp(&right.0));
            let source = Name::from_components(["_fln_source"]);
            for id in ids {
                self.tick()?;
                if !matches!(id.0.leaf_view(), LeafView::Num(index) if index >= first_name)
                    || id.0.parent() != source
                    || id == goal.id
                    || self.txn.mvars.is_assigned(&id)
                    || arguments.iter().any(|subgoal| subgoal.id == id)
                    || extra_goals.iter().any(|subgoal| subgoal.id == id)
                    || self.instance_goals.contains(&id)
                {
                    continue;
                }
                let Some(declaration) = self.txn.mvars.get_decl(&id).cloned() else {
                    continue;
                };
                if declaration.kind != MetavarKind::Natural || declaration.delayed.is_some() {
                    continue;
                }
                let target = self.instantiate(&declaration.type_)?;
                extra_goals.push(ProofGoal {
                    id,
                    target,
                    lctx: declaration.lctx,
                    introduced: Vec::new(),
                    no_implicit_lambda: false,
                });
            }
        }
        // Mirror `result.forM (·.headBetaType)` (`Lean/Meta/Tactic/Apply.lean:232`):
        // head-beta-reduce each newly exposed subgoal target after unification.
        for subgoal in &mut arguments {
            let instantiated = self.instantiate(&subgoal.target)?;
            subgoal.target = self.head_beta(instantiated)?;
        }
        for subgoal in &mut extra_goals {
            let instantiated = self.instantiate(&subgoal.target)?;
            subgoal.target = self.head_beta(instantiated)?;
        }
        let lowered = self.instantiate(&term.value)?;
        term.value = self.lower_well_founded_call(&lowered)?;
        proof.work.push(Work::Close(goal, term.value));
        if order == ApplyGoalOrder::Telescope {
            // SolveByElim.constructorAfter explicitly uses newGoals := .all.
            // Keep even assigned holes in order; the worklist skips them.
            proof.work.extend(
                arguments
                    .into_iter()
                    .chain(extra_goals)
                    .rev()
                    .map(Work::Goal),
            );
            return Ok(());
        }
        // The pin's apply returns its new goals non-dependent-first
        // (`ApplyConfig.newGoals := ApplyNewGoals.nonDependentFirst`,
        // Init/Meta/Defs.lean:1706): a goal is dependent exactly when another
        // new goal's type mentions its metavariable (`dependsOnOthers`,
        // Lean/Meta/Tactic/Apply.lean:132), and dependent goals come last with
        // each class keeping its telescope order. `constructor`, `left`/`right`
        // and `exists` reach apply with the default config, so they share this
        // order: after `constructor` on `Witness (fun n => n = 7)` the first
        // goal is `?n = 7`, not `n : Nat`. Types are instantiated first so
        // conclusion-matching assignments are visible to the occurs check;
        // goals whose metavariable was already assigned stay in the list and
        // are skipped by advance, as before.
        let mut instantiated = Vec::with_capacity(arguments.len());
        for subgoal in &arguments {
            instantiated.push(self.instantiate(&subgoal.target)?);
        }
        let mut mentioned = std::collections::HashSet::new();
        for (index, type_) in instantiated.iter().enumerate() {
            for id in self.txn.mvars.collect_mvars(type_) {
                if arguments
                    .iter()
                    .enumerate()
                    .any(|(other, subgoal)| other != index && subgoal.id == id)
                {
                    mentioned.insert(id);
                }
            }
        }
        let (non_dependent, dependent): (Vec<_>, Vec<_>) = arguments
            .into_iter()
            .partition(|subgoal| !mentioned.contains(&subgoal.id));
        proof.work.extend(
            non_dependent
                .into_iter()
                .chain(dependent)
                .chain(extra_goals)
                .rev()
                .map(Work::Goal),
        );
        Ok(())
    }
}

/// Decode only the ordinary homogeneous equality head; no lookalike names or
/// Boolean comparisons count as equality propositions.
pub(super) fn equality_target(target: &Expr) -> Option<(Level, Expr, Expr, Expr)> {
    let ExprNode::App { f, a: right } = target.node() else {
        return None;
    };
    let ExprNode::App { f, a: left } = f.node() else {
        return None;
    };
    let ExprNode::App { f, a: alpha } = f.node() else {
        return None;
    };
    let ExprNode::Const { name, levels } = f.node() else {
        return None;
    };
    if name != &Name::from_components(["Eq"]) {
        return None;
    }
    let [level] = levels.as_slice() else {
        return None;
    };
    Some((level.clone(), alpha.clone(), left.clone(), right.clone()))
}
