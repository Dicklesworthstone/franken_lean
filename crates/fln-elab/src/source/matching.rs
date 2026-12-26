//! Exhaustive constructor matching lowered to an admitted dependent recursor.
//!
//! The match compiler is untrusted. It neither evaluates the discriminant to
//! choose a branch nor admits any declarations. Every branch remains an actual
//! minor premise in the generated term. Constrained indices may justify omitted
//! constructors only through retained contradiction proofs; supplied impossible
//! alternatives are refused rather than erased. Both checkers validate the term.
//! Branch bodies elaborate in their written order. Minor types are planned in
//! recursor order, and the completed bodies are assembled in that same order,
//! so stateful macros do not observe a constructor-order permutation of source.
use super::*;
use fln_env::constants::ConstantInfo;
use fln_env::constants::ConstructorVal;
use std::collections::{HashMap, HashSet};
mod conditional_order;
mod infer_family;
mod mutual;
mod nomatch;
pub(in crate::source) mod split_info;
pub(super) use conditional_order::{ConditionalBuild, ConditionalStep};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MatchError {
    ExpectedInductive,
    ExpectedCondition,
    UnsupportedFamily,
    UnrefinedIndices,
    UnrefinedIndexPattern,
    InvalidPattern,
    DuplicateConstructor,
    MissingConstructor,
    WrongArity,
    /// A named variable in a constructor parameter's position. Only a promoted
    /// index makes a parameter explicit; the pin elaborates its argument as an
    /// inaccessible term (`isNextArgAccessible`, vendored
    /// Lean/Elab/PatternVar.lean:178-188), so only `_` fits there.
    InaccessibleParameter,
    DuplicateVariable,
    UnreachableRow,
    UnsupportedGeneralization,
    InvalidMotive,
    MotiveWithGeneralization,
    MotiveWithEquality,
    UnsupportedExplicitMotive,
    /// A tagged definition must normalize to a checked constructor/literal
    /// pattern while retaining every accessible source binder and type.
    UnsupportedDefinitionPattern(&'static str),
    InaccessiblePatternVariable,
}

impl MatchError {
    /// A missing elaboration path cannot refute a tactic alternative, even
    /// when a later branch would also produce a well-typed term.
    pub fn is_capability_gap(&self) -> bool {
        match self {
            Self::UnsupportedFamily
            | Self::UnrefinedIndices
            | Self::UnrefinedIndexPattern
            | Self::UnsupportedGeneralization
            | Self::UnsupportedExplicitMotive
            | Self::UnsupportedDefinitionPattern(_) => true,
            Self::ExpectedInductive
            | Self::ExpectedCondition
            | Self::InvalidPattern
            | Self::DuplicateConstructor
            | Self::MissingConstructor
            | Self::WrongArity
            | Self::InaccessibleParameter
            | Self::DuplicateVariable
            | Self::UnreachableRow
            | Self::InvalidMotive
            | Self::MotiveWithGeneralization
            | Self::MotiveWithEquality
            | Self::InaccessiblePatternVariable => false,
        }
    }
}

impl std::fmt::Display for MatchError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            Self::ExpectedInductive => "match discriminant requires a known inductive type",
            Self::ExpectedCondition => {
                "conditional requires Bool or a decidable proposition; named evidence requires Prop"
            }
            Self::UnsupportedFamily => {
                "elimination requires a supported single family with direct recursion"
            }
            Self::UnrefinedIndices => {
                "indexed elimination currently requires distinct parameter locals as indices"
            }
            Self::UnrefinedIndexPattern => {
                "direct constructor-field indices require index-pattern refinement"
            }
            Self::InvalidPattern => {
                "match requires a constructor with variable fields or a final catch-all"
            }
            Self::DuplicateConstructor => "match repeats a constructor or a catch-all",
            Self::MissingConstructor => "match does not cover every constructor",
            Self::WrongArity => "constructor pattern has the wrong number of explicit fields",
            Self::InaccessibleParameter => {
                "a constructor parameter is inaccessible in a pattern; only `_` may stand there"
            }
            Self::DuplicateVariable => "constructor pattern repeats a variable",
            Self::UnreachableRow => "pattern matrix contains a redundant or unreachable source row",
            Self::UnsupportedGeneralization => {
                "disabled match generalization requires an ordinary nonrecursive unindexed match"
            }
            Self::InvalidMotive => "match motive requires a function type over the discriminant",
            Self::MotiveWithGeneralization => "explicit match motives cannot enable generalization",
            Self::MotiveWithEquality => {
                "explicit match motives cannot bind discriminant equalities"
            }
            Self::UnsupportedExplicitMotive => {
                "explicit match motives currently require an ordinary nonrecursive unindexed match"
            }
            Self::UnsupportedDefinitionPattern(reason) => reason,
            Self::InaccessiblePatternVariable => {
                "an explicit pattern variable occurs only in inaccessible positions after unfolding"
            }
        })
    }
}
fn error(reason: MatchError) -> NatDefinitionElabError {
    failure(SourceInferenceError::Match(reason))
}

#[derive(Clone, Copy)]
pub(super) struct NestedAnonymous<'a> {
    pub(super) fields: &'a [Syntax],
    pub(super) body: &'a Syntax,
    pub(super) depth: u8,
}

#[derive(Clone)]
pub(super) enum BranchBody<'a> {
    Syntax(&'a Syntax),
    NestedAnonymous {
        rest_name: Name,
        nested: NestedAnonymous<'a>,
        generalizing: bool,
    },
}

#[derive(Clone, Copy)]
pub(super) struct MatchParts<'a> {
    pub(super) discriminant: &'a Syntax,
    /// The pin accepts a function *type*, not a type-valued lambda, here.
    /// Its domain guides the discriminant and its body types every branch.
    pub(super) motive: Option<&'a Syntax>,
    pub(super) equation: Option<&'a Syntax>,
    alternatives: &'a [Syntax],
    /// Single-branch right-nested anonymous constructor pattern `⟨p₁, …, pₖ⟩ => body`.
    pub(super) nested_anonymous: Option<NestedAnonymous<'a>>,
    pub(super) generated: bool,
    /// A `match` as written in the source, not one a sugar or the compiler produced.
    written: bool,
    conditional: Option<ConditionalParts<'a>>,
    pub(in crate::source) generalizing: bool,
}

/// What a `match` of `do` notation has in place of a `generalizing` parameter. The pin's is not
/// dependent (vendored Lean/Elab/BuiltinDo/Match.lean): its arms see the locals as they were.
pub(super) fn do_match_mark() -> Syntax {
    let mark = Syntax::node(parser_kind(&["Term", "doMatch"]), Vec::new());
    Syntax::node(Name::from_components(["null"]), vec![mark])
}

/// Whether the `generalizing` slot of a `match` holds [`do_match_mark`].
pub(super) fn is_do_match(slot: &Syntax) -> bool {
    matches!(slot, Syntax::Node { args, .. }
        if matches!(args.as_slice(), [mark] if mark.kind() == Some(&parser_kind(&["Term", "doMatch"]))))
}

/// Read the canonical optional `Term.generalizingParam`. Omitting it has the
/// same dependent-local behavior as `true` at the pin. A `match` of `do` that no declared matcher
/// takes generalizes too: recursive calls are compiled through the locals it refines.
pub(super) fn generalizing_annotation(syntax: &Syntax) -> Result<bool, NatDefinitionElabError> {
    if is_do_match(syntax) {
        return Ok(true);
    }
    let values = expect_null_args(syntax, "optional generalizing parameter")?;
    let [value] = values else {
        return if values.is_empty() {
            Ok(true)
        } else {
            Err(error(MatchError::InvalidPattern))
        };
    };
    let parts = expect_node(
        value,
        &parser_kind(&["Term", "generalizingParam"]),
        5,
        "match generalizing parameter",
    )?;
    expect_atom(&parts[0], "(", "generalizing parameter opening")?;
    expect_atom(&parts[1], "generalizing", "generalizing parameter keyword")?;
    expect_atom(&parts[2], ":=", "generalizing parameter assignment")?;
    expect_atom(&parts[4], ")", "generalizing parameter closing")?;
    let value = parts[3].kind() == Some(&parser_kind(&["Term", "trueVal"]));
    let literal = expect_node(
        &parts[3],
        &parser_kind(&["Term", if value { "trueVal" } else { "falseVal" }]),
        1,
        "literal generalizing parameter",
    )?;
    expect_atom(
        &literal[0],
        if value { "true" } else { "false" },
        "generalizing Boolean",
    )?;
    Ok(value)
}
#[derive(Clone, Copy)]
struct ConditionalParts<'a> {
    /// An explicit evidence binder, including `_`, selects dependent `if`.
    binds_evidence: bool,
    binding: Option<&'a Name>,
    yes: &'a Syntax,
    no: &'a Syntax,
}

pub(super) fn conditional_binding(
    syntax: &Syntax,
) -> Result<Option<&Name>, NatDefinitionElabError> {
    match syntax {
        Syntax::Ident { val, .. }
            if !val.erase_macro_scopes().is_anonymous()
                && val.erase_macro_scopes().parent().is_anonymous() =>
        {
            Ok(Some(val))
        }
        Syntax::Atom { val, .. } if val == "_" => Ok(None),
        _ if syntax.kind() == Some(&parser_kind(&["Term", "hole"])) => {
            let parts = expect_node(
                syntax,
                &parser_kind(&["Term", "hole"]),
                1,
                "anonymous conditional evidence",
            )?;
            expect_atom(&parts[0], "_", "anonymous conditional evidence")?;
            Ok(None)
        }
        _ => Err(error(MatchError::InvalidPattern)),
    }
}
impl<'a> MatchParts<'a> {
    pub(in crate::source) fn is_conditional(&self) -> bool {
        self.conditional.is_some()
    }

    pub(super) fn nested_anonymous(nested: NestedAnonymous<'a>, generalizing: bool) -> Self {
        Self {
            discriminant: nested.body,
            motive: None,
            equation: None,
            alternatives: &[],
            nested_anonymous: Some(nested),
            generated: true,
            written: false,
            conditional: None,
            generalizing,
        }
    }
}
pub(super) struct MatchPatterns<'a> {
    pub(super) constructors: HashMap<Name, (Vec<Option<Name>>, BranchBody<'a>)>,
    pub(super) fallback: Option<(Option<Name>, &'a Syntax)>,
    pub(super) order: Vec<Name>,
    /// Written constructor order and field names, which recursor argument order loses.
    pub(super) split_info: Option<KVMap>,
    /// Whether the `Nat.succ` alternative came from a written offset pattern `p + k`.
    pub(super) nat_offset_succ: bool,
    /// Whether the `Nat.zero` alternative came from a written literal `0` pattern.
    pub(super) nat_lit_zero: bool,
    /// Whether the `Nat.zero` alternative came from an `Int` literal `0` pattern.
    pub(super) int_lit_zero: bool,
    /// Whether the `Int.ofNat` alternative came from `(p : Nat)` or `Nat.cast p`.
    pub(super) int_nat_cast: bool,
    /// Whether the `Int.negSucc` alternative came from `-(p + 1 : Nat)`.
    pub(super) int_neg_nat_cast: bool,
}
pub(super) enum MatchStart<'a> {
    Conditional(Box<ConditionalBuild<'a>>),
    Regular(Box<MatchBuild<'a>>),
    Refined(tactics::ProofState<'a>),
}
struct Branch<'a> {
    constructor: fln_env::constants::ConstructorVal,
    fields: Option<Vec<Option<Name>>>,
    whole: Option<Name>,
    body: BranchBody<'a>,
    minor: usize,
    minor_type: Expr,
    nat_offset: bool,
    nat_lit_zero: bool,
    int_lit_zero: bool,
    int_nat_cast: bool,
    int_neg_nat_cast: bool,
}
struct DirectMatch<'a> {
    body: Option<BranchBody<'a>>,
    whole: Option<Name>,
    fields: Vec<(Name, Typed)>,
}
pub(super) struct MatchBuild<'a> {
    direct: Option<DirectMatch<'a>>,
    recursive: bool,
    unrefined_capture: bool,
    saved: LocalContext,
    target: Expr,
    major: Typed,
    family: Name,
    parameters: Vec<Expr>,
    indices: Vec<LocalDecl>,
    generalized: Vec<LocalDecl>,
    motive_obligation: Option<Typed>,
    levels: Vec<Level>,
    recursor: Typed,
    branches: std::collections::VecDeque<Branch<'a>>,
    completed_minors: Vec<Option<Typed>>,
    pub(super) split_info: Option<KVMap>,
}
pub(super) struct BranchBinders {
    // Old indices whose direct field patterns lack an index-equation witness.
    // A branch may use the fresh constructor fields, but not capture these
    // original locals (including transitively through retained lets/types).
    unrefined: HashSet<FVarId>,
    hypotheses: Vec<(FVarId, FVarId)>,
    locals: Vec<LocalDecl>,
    type_: Expr,
    minor: Option<usize>,
    source_target: Option<Expr>,
    specializations: Vec<(FVarId, Expr)>,
}

/// The written branch is typed before the equation compiler relates its fresh
/// constructor fields to the original inputs. Those equations justify the
/// eventual recursor term; they do not change the types of names in the source.
#[derive(Clone)]
pub(super) struct SourceMatchTyping {
    saved: LocalContext,
    target: Expr,
    major: FVarId,
    family: Name,
    parameters: usize,
    indices: Vec<LocalDecl>,
    generalized: Vec<LocalDecl>,
}

#[derive(Clone)]
pub(super) struct SourceBranchTyping {
    pub(super) lctx: LocalContext,
    pub(super) target: Expr,
    /// Source-only generalized locals first, followed by the checked equation
    /// compiler's substitutions, in the order in which it performed them.
    pub(super) replacements: Vec<(FVarId, Expr)>,
}
pub(super) enum MatchStep<'a> {
    Branch {
        syntax: &'a Syntax,
        expected: Expr,
        binders: BranchBinders,
    },
    NestedAnonymous {
        major: Typed,
        nested: NestedAnonymous<'a>,
        generalizing: bool,
        expected: Expr,
        binders: BranchBinders,
    },
    Complete(Typed),
}

pub(super) fn pattern_name(syntax: &Syntax) -> Result<Option<Name>, NatDefinitionElabError> {
    if let Syntax::Ident { val, .. } = syntax {
        // Quotation-generated pattern binders are atomic before macro scopes
        // are attached. Retain the scoped identity for local lookup; erasing
        // it here would capture caller variables in the branch body.
        let unscoped = val.erase_macro_scopes();
        if unscoped.is_anonymous() || !unscoped.parent().is_anonymous() {
            return Err(error(MatchError::InvalidPattern));
        }
        return Ok(Some(val.clone()));
    }
    let parts = expect_node(
        syntax,
        &parser_kind(&["Term", "hole"]),
        1,
        "wildcard pattern",
    )?;
    expect_atom(&parts[0], "_", "wildcard")?;
    Ok(None)
}
impl Context {
    /// Independent local indices can be generalized without inventing index
    /// equalities. Repeated, fixed and let-bound indices need an equation
    /// refinement compiler, so they are not silently treated as independent.
    pub(super) fn elimination_index_locals(
        &mut self,
        values: &[Expr],
    ) -> Result<Vec<LocalDecl>, NatDefinitionElabError> {
        let mut seen = HashSet::new();
        let mut indices = Vec::new();
        for value in values {
            self.tick()?;
            let value = self.instantiate(value)?;
            let ExprNode::FVar { id } = value.node() else {
                return Err(error(MatchError::UnrefinedIndices));
            };
            let local = self
                .txn
                .lctx
                .find(id)
                .cloned()
                .ok_or_else(|| error(MatchError::UnrefinedIndices))?;
            if local.value.is_some() || !seen.insert(id.clone()) {
                return Err(error(MatchError::UnrefinedIndices));
            }
            indices.push(local);
        }
        Ok(indices)
    }

    pub(super) fn elimination_result_indices(
        &mut self,
        type_: &Expr,
        family: &Name,
        parameters: usize,
        indices: usize,
    ) -> Result<Vec<Expr>, NatDefinitionElabError> {
        let type_ = self.whnf(type_)?;
        let mut head = &type_;
        let mut values = Vec::new();
        while let ExprNode::App { f, a } = head.node() {
            self.tick()?;
            values.push(a.clone());
            head = f;
        }
        if !matches!(head.node(), ExprNode::Const { name, .. } if name == family)
            || values.len() != parameters + indices
        {
            return Err(error(MatchError::UnsupportedFamily));
        }
        values.reverse();
        Ok(values.split_off(parameters))
    }

    pub(super) fn match_parts<'a>(
        &mut self,
        syntax: &'a Syntax,
    ) -> Result<MatchParts<'a>, NatDefinitionElabError> {
        // The pin's `if` notations (`Init/Prelude.lean`): `termIfThenElse` and, with evidence,
        // `termDepIfThenElse`, whose name is a `binderIdent`.
        let dependent = syntax.kind() == Some(&Name::from_components(["termDepIfThenElse"]));
        if dependent || syntax.kind() == Some(&Name::from_components(["termIfThenElse"])) {
            let kind = syntax.kind().expect("a node").clone();
            let parts = expect_node(syntax, &kind, if dependent { 8 } else { 6 }, "conditional")?;
            let (binding, rest) = if dependent {
                let name = expect_node(
                    &parts[1],
                    &Name::from_components(["Lean", "binderIdent"]),
                    1,
                    "conditional evidence",
                )?;
                expect_atom(&parts[2], ":", "conditional evidence separator")?;
                (conditional_binding(&name[0])?, &parts[3..])
            } else {
                (None, &parts[1..])
            };
            expect_atom(&parts[0], "if", "conditional keyword")?;
            expect_atom(&rest[1], "then", "conditional then")?;
            expect_atom(&rest[3], "else", "conditional else")?;
            return Ok(MatchParts {
                discriminant: &rest[0],
                motive: None,
                equation: None,
                alternatives: &[],
                nested_anonymous: None,
                generated: true,
                written: false,
                generalizing: true,
                conditional: Some(ConditionalParts {
                    binds_evidence: dependent,
                    binding,
                    yes: &rest[2],
                    no: &rest[4],
                }),
            });
        }
        if syntax.kind() == Some(&parser_kind(&["Term", "ifThenElse"])) {
            let parts = expect_node(
                syntax,
                &parser_kind(&["Term", "ifThenElse"]),
                7,
                "conditional",
            )?;
            expect_atom(&parts[0], "if", "conditional keyword")?;
            expect_atom(&parts[3], "then", "conditional then")?;
            expect_atom(&parts[5], "else", "conditional else")?;
            let (binds_evidence, binding) =
                match expect_null_args(&parts[1], "conditional evidence")? {
                    [] => (false, None),
                    [binder, colon] => {
                        expect_atom(colon, ":", "conditional evidence separator")?;
                        (true, conditional_binding(binder)?)
                    }
                    _ => return Err(error(MatchError::InvalidPattern)),
                };
            return Ok(MatchParts {
                discriminant: &parts[2],
                motive: None,
                equation: None,
                alternatives: &[],
                nested_anonymous: None,
                generated: true,
                written: false,
                generalizing: true,
                conditional: Some(ConditionalParts {
                    binds_evidence,
                    binding,
                    yes: &parts[4],
                    no: &parts[6],
                }),
            });
        }
        let generated = syntax.kind() == Some(&parser_kind(&["Term", "matchMatrix"]));
        let parts = expect_node(
            syntax,
            &parser_kind(&["Term", if generated { "matchMatrix" } else { "match" }]),
            6,
            "match expression",
        )?;
        expect_atom(&parts[0], "match", "match keyword")?;
        let mut generalizing = generalizing_annotation(&parts[1])?;
        let motive = match expect_null_args(&parts[2], "optional match motive")? {
            [] => None,
            [motive] => {
                let motive = expect_node(
                    motive,
                    &parser_kind(&["Term", "motive"]),
                    5,
                    "explicit match motive",
                )?;
                expect_atom(&motive[0], "(", "match motive opening")?;
                expect_atom(&motive[1], "motive", "match motive keyword")?;
                expect_atom(&motive[2], ":=", "match motive assignment")?;
                expect_atom(&motive[4], ")", "match motive closing")?;
                if generalizing
                    && !expect_null_args(&parts[1], "generalizing parameter")?.is_empty()
                {
                    return Err(error(MatchError::MotiveWithGeneralization));
                }
                // Lean/Elab/Match.lean, elabMatchAux: an explicit motive
                // disables generalization even when no flag was written.
                generalizing = false;
                Some(&motive[3])
            }
            _ => return Err(error(MatchError::InvalidMotive)),
        };
        let [discriminant] = expect_null_args(&parts[3], "single discriminant")? else {
            return Err(error(MatchError::InvalidPattern));
        };
        let discriminant = expect_node(
            discriminant,
            &parser_kind(&["Term", "matchDiscr"]),
            2,
            "discriminant",
        )?;
        let equation = match expect_null_args(&discriminant[0], "pattern equality binder")? {
            [] => None,
            [name, colon] => {
                // The generated grammar represents an anonymous binder as
                // Term.hole; the bounded parser retains its original atom.
                // Both select equality generalization, even without a name.
                conditional_binding(name)?;
                expect_atom(colon, ":", "pattern equality colon")?;
                Some(name)
            }
            _ => return Err(error(MatchError::InvalidPattern)),
        };
        if motive.is_some() && equation.is_some() {
            return Err(error(MatchError::MotiveWithEquality));
        }
        expect_atom(&parts[4], "with", "match alternatives keyword")?;
        let alternatives = expect_node(
            &parts[5],
            &parser_kind(&["Term", "matchAlts"]),
            1,
            "match alternatives",
        )?;
        let alternatives = expect_null_args(&alternatives[0], "match alternatives")?;
        if alternatives.is_empty() {
            return Err(error(MatchError::MissingConstructor));
        }
        if alternatives.len() > 256 {
            return Err(failure(SourceInferenceError::ResourceLimit));
        }
        Ok(MatchParts {
            discriminant: &discriminant[1],
            motive,
            equation,
            alternatives,
            nested_anonymous: None,
            generated,
            written: matches!(&parts[0], Syntax::Atom { info, .. }
                if matches!(info, fln_syntax::source::SourceInfo::Original { .. })),
            conditional: None,
            generalizing,
        })
    }

    /// [`Self::recheck_identifiers`] for a single-discriminant `match` as written, before its
    /// discriminant elaborates.
    pub(super) fn recheck_written_discriminant(
        &mut self,
        parts: &MatchParts<'_>,
    ) -> Result<(), NatDefinitionElabError> {
        if !parts.written
            || parts.generated
            || parts.conditional.is_some()
            || parts.motive.is_some()
            || self.simple_match(parts.alternatives)
        {
            return Ok(());
        }
        self.recheck_identifiers(std::slice::from_ref(parts.discriminant))
    }

    /// `match d with | y => e` with `y` a pattern variable, which the pin elaborates as
    /// `let y := d; e`, elaborating `d` once (`expandSimpleMatch`; `isPatternVar`: an
    /// identifier naming no constructor).
    pub(super) fn simple_match(&mut self, alternatives: &[Syntax]) -> bool {
        let [alternative] = alternatives else {
            return false;
        };
        let Syntax::Node { args, .. } = alternative else {
            return false;
        };
        let Some(Syntax::Node { args: rows, .. }) = args.get(1) else {
            return false;
        };
        let [Syntax::Node { args: row, .. }] = rows.as_slice() else {
            return false;
        };
        let [Syntax::Ident { val, .. }] = row.as_slice() else {
            return false;
        };
        let resolved = self.resolve_source_name(val).ok().flatten();
        let constructor = resolved
            .as_ref()
            .is_some_and(|name| matches!(self.txn.env.find(name), Some(ConstantInfo::Ctor(_))));
        // A nullary tagged definition is a pattern, not a catch-all binding.
        // A malformed journal cannot turn it into a catch-all either; the
        // matrix path reports the typed metadata failure.
        let tagged = crate::match_pattern::read(&self.txn.env).map_or(true, |tags| {
            resolved.as_ref().is_some_and(|name| tags.contains(name))
        });
        !constructor && !tagged && (val.parent().is_anonymous() || resolved.is_some())
    }

    pub(super) fn match_apply(
        &mut self,
        mut function: Typed,
        argument: Typed,
    ) -> Result<Typed, NatDefinitionElabError> {
        self.tick()?;
        let type_ = self.whnf(&function.type_)?;
        let ExprNode::ForallE {
            binder_type, body, ..
        } = type_.node()
        else {
            return Err(error(MatchError::UnsupportedFamily));
        };
        self.constrain_type(&argument.type_, binder_type)?;
        function.value = Expr::app(function.value, argument.value.clone());
        function.type_ = self.substitute(body, &argument.value)?;
        Ok(function)
    }

    fn indexed_match_motive(
        &mut self,
        target: &Expr,
        major: &Typed,
        family_type: &Expr,
        indices: &[LocalDecl],
    ) -> Result<Expr, NatDefinitionElabError> {
        let body = if let ExprNode::FVar { id } = major.value.node() {
            target
                .abstract_fvar(id, 0)
                .map_err(|_| failure(SourceInferenceError::Scope))?
        } else {
            // The pin's motive abstracts the discriminant expression itself via
            // `Meta.kabstract` (head-keyed `isDefEq`), including applications
            // such as `inst a a` or `Nat.decLt 0 y` where `@&` leaves `MData`
            // on numeral types.
            let value = self.instantiate(&major.value)?;
            self.kabstract_defeq(target, &value)?
        };
        let mut motive = Expr::lam(
            Name::anonymous(),
            family_type.clone(),
            body,
            BinderInfo::Default,
        );
        for index in indices.iter().rev() {
            self.tick()?;
            motive = Expr::lam(
                index.user_name.clone(),
                self.instantiate(&index.type_)?,
                motive
                    .abstract_fvar(&index.id, 0)
                    .map_err(|_| failure(SourceInferenceError::Scope))?,
                index.binder_info,
            );
        }
        Ok(motive)
    }

    /// Save the ordinary source telescope before constrained case analysis
    /// introduces and solves its private index equations. Fixed expressions,
    /// repeated indices, named equations and generated matrix columns retain
    /// their existing dedicated refinement paths.
    pub(super) fn source_match_typing(
        &mut self,
        parts: MatchParts<'_>,
        major: &Typed,
        target: &Expr,
    ) -> Result<Option<SourceMatchTyping>, NatDefinitionElabError> {
        if !parts.written
            || parts.generated
            || !parts.generalizing
            || parts.equation.is_some()
            || parts.conditional.is_some()
        {
            return Ok(None);
        }
        let ExprNode::FVar { id: major_id } = major.value.node() else {
            return Ok(None);
        };
        let family_type = self.whnf(&major.type_)?;
        let mut head = &family_type;
        let mut arguments = Vec::new();
        while let ExprNode::App { f, a } = head.node() {
            self.tick()?;
            arguments.push(a.clone());
            head = f;
        }
        arguments.reverse();
        let ExprNode::Const { name, .. } = head.node() else {
            return Ok(None);
        };
        let Some(ConstantInfo::Induct(family)) = self.txn.env.find(name).cloned() else {
            return Ok(None);
        };
        if family.num_indices == 0
            || arguments.len() != family.num_params as usize + family.num_indices as usize
        {
            return Ok(None);
        }
        let index_values = arguments.split_off(family.num_params as usize);
        let indices = match self.elimination_index_locals(&index_values) {
            Ok(indices) => indices,
            Err(NatDefinitionElabError::Inference(SourceInferenceError::Match(
                MatchError::UnrefinedIndices,
            ))) => return Ok(None),
            Err(problem) => return Err(problem),
        };
        let mut dependencies: HashSet<_> = indices.iter().map(|local| local.id.clone()).collect();
        for parameter in &arguments {
            if !self
                .elimination_reads(parameter)?
                .is_disjoint(&dependencies)
            {
                return Ok(None);
            }
        }
        dependencies.insert(major_id.clone());
        let saved = self.txn.lctx.clone();
        let mut generalized = Vec::new();
        for local in saved.decls() {
            self.tick()?;
            if local.value.is_none()
                && local.binder_info != BinderInfo::InstImplicit
                && local.id != *major_id
                && !indices.iter().any(|index| index.id == local.id)
                && !self
                    .elimination_reads(&local.type_)?
                    .is_disjoint(&dependencies)
            {
                dependencies.insert(local.id.clone());
                generalized.push(local.clone());
            }
        }
        Ok(Some(SourceMatchTyping {
            saved,
            target: target.clone(),
            major: major_id.clone(),
            family: name.clone(),
            parameters: family.num_params as usize,
            indices,
            generalized,
        }))
    }

    /// Open the source alternative using the constructor's original fresh
    /// fields. In particular, `v : P a` remains at that type when the branch
    /// expects `P x`; only an actual pattern binder named `v` shadows it.
    pub(super) fn source_match_branch_typing(
        &mut self,
        source: &SourceMatchTyping,
        constructor: &Expr,
        fields: &[LocalDecl],
        whole: Option<&LocalDecl>,
    ) -> Result<SourceBranchTyping, NatDefinitionElabError> {
        let backend = self.txn.lctx.clone();
        let result = (|| {
            self.txn.lctx = source.saved.clone();
            for local in fields {
                self.tick()?;
                tactics::eliminate::add_local(&mut self.txn.lctx, local);
            }
            let constructor_type = self
                .known_type(constructor)?
                .ok_or_else(|| error(MatchError::UnsupportedFamily))?;
            let indices = self.elimination_result_indices(
                &constructor_type,
                &source.family,
                source.parameters,
                source.indices.len(),
            )?;
            let mut specialization: Vec<_> = source
                .indices
                .iter()
                .zip(indices)
                .map(|(local, value)| (local.id.clone(), value))
                .collect();
            specialization.push((source.major.clone(), constructor.clone()));
            let mut replacements = Vec::new();
            for old in &source.generalized {
                self.tick()?;
                let type_ = self.specialize_locals(&old.type_, &specialization)?;
                let id = FVarId(self.fresh_name()?);
                let name = if fields.iter().any(|field| field.user_name == old.user_name)
                    || whole.is_some_and(|whole| whole.user_name == old.user_name)
                {
                    Name::anonymous()
                } else {
                    old.user_name.clone()
                };
                self.txn
                    .lctx
                    .add_param(id.clone(), name, type_, old.binder_info);
                specialization.push((old.id.clone(), Expr::fvar(id.clone())));
                replacements.push((id, Expr::fvar(old.id.clone())));
            }
            if let Some(whole) = whole {
                tactics::eliminate::add_local(&mut self.txn.lctx, whole);
            }
            let target = self.specialize_locals(&source.target, &specialization)?;
            self.prune_generalized_match_locals(&source.generalized, &target)?;
            Ok(SourceBranchTyping {
                lctx: self.txn.lctx.clone(),
                target,
                replacements,
            })
        })();
        self.txn.lctx = backend;
        result
    }

    /// A generalized source local is replaced by the branch's new binder.
    /// Keep an old identity only when a retained type or let value needs it;
    /// otherwise tactics and instance search must not recover old evidence
    /// through a shadowed local that the reference branch no longer contains.
    fn prune_generalized_match_locals(
        &mut self,
        generalized: &[LocalDecl],
        expected: &Expr,
    ) -> Result<(), NatDefinitionElabError> {
        if generalized.is_empty() {
            return Ok(());
        }
        let candidates: HashSet<_> = generalized.iter().map(|local| local.id.clone()).collect();
        let context = self.txn.lctx.clone();
        let target_reads = self.elimination_reads(expected)?;
        let mut reads = Vec::new();
        for local in context.decls() {
            let mut dependencies = self.elimination_reads(&local.type_)?;
            if let Some(value) = &local.value {
                dependencies.extend(self.elimination_reads(value)?);
            }
            reads.push(dependencies);
        }
        let mut retained = vec![true; context.len()];
        for (index, local) in context.decls().iter().enumerate().rev() {
            self.tick()?;
            if !candidates.contains(&local.id) || target_reads.contains(&local.id) {
                continue;
            }
            let mut needed = false;
            for (other, dependencies) in reads.iter().enumerate() {
                self.tick()?;
                if other != index && retained[other] && dependencies.contains(&local.id) {
                    needed = true;
                    break;
                }
            }
            if !needed {
                retained[index] = false;
            }
        }
        self.txn.lctx = LocalContext::new();
        for (local, keep) in context.decls().iter().zip(retained) {
            if keep {
                tactics::eliminate::add_local(&mut self.txn.lctx, local);
            }
        }
        Ok(())
    }

    /// Validate under the source snapshot, then translate the term through the
    /// equation compiler's recorded transformations. The closed proof stays
    /// outside those substitutions, so lowering cannot repair a bad annotation
    /// or a use of an original local at a constructor's dependent type.
    pub(super) fn finish_source_match_branch(
        &mut self,
        source: SourceBranchTyping,
        term: Typed,
    ) -> Result<Typed, NatDefinitionElabError> {
        self.txn.lctx = source.lctx;
        self.resolve_instances(false)?;
        self.flush(false)?;
        self.ensure_tactic_term_type(&term.type_, &source.target)?;
        let (captured, obligation) =
            self.source_branch_typing_obligation(&term.value, &source.target)?;
        let value = self.specialize_locals(&captured.value, &source.replacements)?;
        let type_ = self.specialize_locals(&captured.type_, &source.replacements)?;
        Ok(Typed {
            value: Expr::let_e(
                Name::anonymous(),
                obligation.type_,
                obligation.value,
                value,
                false,
            ),
            type_,
        })
    }

    /// The pin waits for an unavailable discriminant type before elaborating
    /// its patterns (`Lean/Elab/Match.lean`, `tryPostponeIfDiscrTypeIsMVar`).
    /// Keep constructor-family inference available when a named constructor
    /// already determines the type; anonymous and relative patterns must wait
    /// for the containing application's later arguments instead.
    pub(super) fn unavailable_match_discriminant(
        &mut self,
        parts: &MatchParts<'_>,
        type_: &Expr,
    ) -> Result<Option<MVarId>, NatDefinitionElabError> {
        if parts.motive.is_some() || self.application_type_unavailable(type_)?.is_none() {
            return Ok(None);
        }
        // Mirror `wait_if_type_mvar%` in Lean's `if` macro (`Init/Notation.lean:477,492`):
        // postpone conditionals whose condition type is still an unassigned metavariable
        // owned by an enclosing argument (e.g. `(fun b => if b then ...) <$> p a`).
        if parts.is_conditional() {
            return self.application_type_unavailable(type_);
        }
        self.infer_match_family(parts, type_)?;
        self.application_type_unavailable(type_)
    }

    /// Mirror `elabAnonymousCtor`'s right-nesting (`Lean/Elab/BuiltinNotation.lean:62`)
    /// for anonymous constructor patterns (`⟨a, b, c⟩` on a 2-field constructor like
    /// `And.intro`, `Prod.mk`, or `Exists.intro`): bind the first `explicit - 1`
    /// explicit fields plus a fresh `#rest` field, and schedule `⟨p_explicit, …, pₖ⟩`
    /// against `#rest` directly on the heap worklist without recursive `term_prepared`
    /// frames or owned syntax rewriting.
    #[allow(clippy::too_many_arguments)]
    fn match_anonymous_pattern_branch<'a>(
        &mut self,
        constructor: &ConstructorVal,
        induct_name: &Name,
        arguments: &'a [Syntax],
        alt_body: &'a Syntax,
        depth: u8,
        generalizing: bool,
        generated: bool,
    ) -> Result<(Vec<Option<Name>>, BranchBody<'a>), NatDefinitionElabError> {
        const MAX_ANONYMOUS_PATTERN_NEST_DEPTH: u8 = 64;
        let explicit = anonymous_ctor::explicit_fields(constructor)?;
        if arguments.len() > explicit
            && explicit >= 1
            && depth < MAX_ANONYMOUS_PATTERN_NEST_DEPTH
            && !(explicit == 1 && single_explicit_field_head(constructor) == Some(induct_name))
        {
            let rest_name = self.matrix_name()?;
            let parameters = constructor.num_params as usize;
            let mut type_ = &constructor.base.type_;
            let mut fields = Vec::with_capacity(constructor.num_fields as usize);
            let mut explicit_seen = 0usize;
            for index in 0..(parameters + constructor.num_fields as usize) {
                self.tick()?;
                let ExprNode::ForallE {
                    body, binder_info, ..
                } = type_.node()
                else {
                    return Err(error(MatchError::UnsupportedFamily));
                };
                if index >= parameters {
                    if matches!(binder_info, BinderInfo::Default) {
                        if explicit_seen + 1 < explicit {
                            fields.push(pattern_name(&arguments[explicit_seen])?);
                        } else {
                            fields.push(Some(rest_name.clone()));
                        }
                        explicit_seen += 1;
                    } else {
                        fields.push(None);
                    }
                }
                type_ = body;
            }
            let mut names = HashSet::new();
            if fields
                .iter()
                .flatten()
                .any(|field| !names.insert(field.clone()))
            {
                return Err(error(MatchError::DuplicateVariable));
            }
            return Ok((
                fields,
                BranchBody::NestedAnonymous {
                    rest_name,
                    nested: NestedAnonymous {
                        fields: &arguments[explicit - 1..],
                        body: alt_body,
                        depth: depth + 1,
                    },
                    generalizing,
                },
            ));
        }
        let arg_refs: Vec<_> = arguments.iter().collect();
        let normalized = patterns::arguments::normalize(self, &arg_refs, constructor)?;
        let parameters = constructor.num_params as usize;
        let mut fields = Vec::with_capacity(normalized.len());
        for argument in normalized {
            self.tick()?;
            fields.push(argument.map(pattern_name).transpose()?.flatten());
        }
        let inaccessible = |field: &Option<Name>| match field {
            None => true,
            Some(name) => {
                generated
                    && name.parent().is_anonymous()
                    && matches!(name.leaf_view(), LeafView::Num(_))
            }
        };
        if !fields[..parameters].iter().all(inaccessible) {
            return Err(error(MatchError::InaccessibleParameter));
        }
        for column in fields.drain(..parameters).flatten() {
            self.inaccessible_columns.insert(column);
        }
        let mut names = HashSet::new();
        if fields
            .iter()
            .flatten()
            .any(|field| !names.insert(field.clone()))
        {
            return Err(error(MatchError::DuplicateVariable));
        }
        Ok((fields, BranchBody::Syntax(alt_body)))
    }

    pub(super) fn start_match<'a>(
        &mut self,
        parts: MatchParts<'a>,
        major: Typed,
        expected: Option<Expr>,
        explicit_motive: Option<Expr>,
    ) -> Result<MatchStart<'a>, NatDefinitionElabError> {
        if let Some(conditional) = parts.conditional {
            return self
                .start_conditional(conditional, major, expected)
                .map(|state| MatchStart::Conditional(Box::new(state)));
        }
        let mut major = major;
        let expected = if let Some(motive) = &explicit_motive {
            let ExprNode::ForallE {
                binder_type, body, ..
            } = motive.node()
            else {
                return Err(error(MatchError::InvalidMotive));
            };
            self.constrain_type(&major.type_, binder_type)?;
            let target = self.substitute(body, &major.value)?;
            if let Some(expected) = &expected {
                self.constrain_type(&target, expected)?;
            }
            Some(target)
        } else {
            expected
        };
        self.infer_match_family(&parts, &major.type_)?;
        // A match as written is refused where the pin refuses its patterns' types; the lowering
        // below would solve index equations the pin leaves alone (`pattern_typing`).
        if parts.written && parts.equation.is_none() && parts.conditional.is_none() {
            self.check_pattern_typing(
                &[(major.value.clone(), major.type_.clone())],
                parts.alternatives,
            )?;
        }
        if let Some(state) = self.known_matrix_constructor(parts, &major, expected.as_ref())? {
            return Ok(MatchStart::Regular(Box::new(state)));
        }
        // Keep the existing direct/index-polymorphic path, including recursive
        // call lowering. Only the precise index-shape refusal selects the
        // equation-refining backend; typing faults and resource stops propagate.
        let recursive = self.is_recursive_match(&major.value);
        let well_founded = self.well_founded_continuation().is_some();
        if explicit_motive.is_some() && (parts.generated || recursive || well_founded) {
            return Err(error(MatchError::UnsupportedExplicitMotive));
        }
        if !parts.generalizing && (recursive || well_founded) {
            return Err(error(MatchError::UnsupportedGeneralization));
        }
        if well_founded && parts.generated && parts.conditional.is_none() {
            major = self.well_founded_match_input(major)?;
        }
        // When `parts.equation.is_some()` inside a well-founded definition
        // (e.g. `match hwi : w - k with ... termination_by w - k`),
        // `start_refined_match` generalizes ONLY a fresh local `name` plus
        // `equality : major = name`, leaving all original captured arguments
        // and the well-founded continuation untouched in every branch.
        let matrix_alias_major = !recursive
            && !well_founded
            && explicit_motive.is_none()
            && parts.generalizing
            && matches!(
                major.value.node(),
                ExprNode::FVar { id }
                    if self.matrix_aliases.contains_key(id)
                        || self.matrix_aliases.values().any(|alias| alias == &major.value)
            );
        if parts.equation.is_some()
            || (parts.generated || matrix_alias_major) && !recursive && !well_founded
        {
            // Earlier columns may occur in later discriminant types. The
            // shared elimination engine generalizes that entire dependency
            // cone; treating each split as an independent case loses it.
            return self
                .start_refined_match(parts, major, expected, recursive)
                .map(MatchStart::Refined);
        }
        let saved = self.clone();
        let has_explicit_motive = explicit_motive.is_some();
        match self.start_regular_match(parts, major.clone(), expected.clone(), explicit_motive) {
            Ok(build) => Ok(MatchStart::Regular(Box::new(build))),
            Err(NatDefinitionElabError::Inference(SourceInferenceError::Match(
                MatchError::UnrefinedIndices | MatchError::UnrefinedIndexPattern,
            ))) if !well_founded => {
                let spent = self.txn.budget.heartbeats_consumed;
                *self = saved;
                self.txn.budget.heartbeats_consumed = spent;
                self.start_refined_match(parts, major, expected, recursive)
                    .map(MatchStart::Refined)
            }
            Err(NatDefinitionElabError::Inference(SourceInferenceError::Match(
                MatchError::MissingConstructor,
            ))) if !well_founded && !has_explicit_motive && parts.generalizing => {
                let spent = self.txn.budget.heartbeats_consumed;
                *self = saved;
                self.txn.budget.heartbeats_consumed = spent;
                self.start_refined_match(parts, major, expected, recursive)
                    .map(MatchStart::Refined)
            }
            Err(error) => Err(error),
        }
    }

    fn start_regular_match<'a>(
        &mut self,
        parts: MatchParts<'a>,
        major: Typed,
        expected: Option<Expr>,
        explicit_motive: Option<Expr>,
    ) -> Result<MatchBuild<'a>, NatDefinitionElabError> {
        self.resolve_instances(false)?;
        self.flush(false)?;
        let family_type = self.whnf(&major.type_)?;
        let mut head = &family_type;
        let mut parameters = Vec::new();
        while let ExprNode::App { f, a } = head.node() {
            self.tick()?;
            parameters.push(a.clone());
            head = f;
        }
        parameters.reverse();
        let ExprNode::Const { name, levels } = head.node() else {
            return Err(error(MatchError::ExpectedInductive));
        };
        let Some(ConstantInfo::Induct(family)) = self.txn.env.find(name).cloned() else {
            return Err(error(MatchError::ExpectedInductive));
        };
        if family.is_unsafe
            || family.all.is_empty()
            || family.all.len() > 8
            || !family.all.contains(name)
            || parameters.len() != family.num_params as usize + family.num_indices as usize
            || levels.len() != family.base.level_params.len()
        {
            return Err(error(MatchError::UnsupportedFamily));
        }
        if family.ctors.len() > 256 {
            return Err(failure(SourceInferenceError::ResourceLimit));
        }
        if explicit_motive.is_some() && family.num_indices != 0 {
            return Err(error(MatchError::UnsupportedExplicitMotive));
        }
        let recursor_name = Name::str(name.clone(), "rec");
        let Some(ConstantInfo::Rec(rec)) = self.txn.env.find(&recursor_name).cloned() else {
            return Err(error(MatchError::UnsupportedFamily));
        };
        if rec.is_unsafe
            || rec.num_indices != family.num_indices
            || rec.num_params != family.num_params
            || rec.num_motives as usize != family.all.len() + family.num_nested as usize
            || (rec.num_motives == 1 && rec.num_minors as usize != family.ctors.len())
            || rec.rules.len() != family.ctors.len()
            || rec.all != family.all
            || !(rec.base.level_params == family.base.level_params
                || (rec.base.level_params.len() == levels.len() + 1
                    && rec.base.level_params[1..] == family.base.level_params))
        {
            return Err(error(MatchError::UnsupportedFamily));
        }
        let index_values = parameters.split_off(family.num_params as usize);
        let target = match expected {
            Some(target) => self.instantiate(&target)?,
            None => {
                let sort = self.type_expected()?;
                self.hole(sort)?
            }
        };
        let recursive = self.recursive_match(&major.value);
        // Direct hypotheses do not expose descendants inside a nested field.
        // A single nested family can retry with its admitted below dictionary;
        // mutual function recursion still needs a separate call-graph proof.
        if recursive && rec.num_motives > 1 {
            if family.all.len() == 1 && family.num_nested != 0 {
                return Err(failure(SourceInferenceError::Recursion(
                    recursion::RecursionError::NotDecreasing,
                )));
            }
            return Err(error(MatchError::UnsupportedFamily));
        }
        // A sole variable/wildcard pattern does not refine any index. Lower it
        // to a checked local binding, retaining the original discriminant type.
        // In particular, `match xs with | _ => xs` must not force `xs` to have
        // every constructor's result type.
        if !recursive && explicit_motive.is_none() && parts.alternatives.len() == 1 {
            let alt = expect_node(
                &parts.alternatives[0],
                &parser_kind(&["Term", "matchAlt"]),
                4,
                "match alternative",
            )?;
            expect_atom(&alt[0], "|", "alternative separator")?;
            if !matches!(&alt[2], Syntax::Atom { val, .. } if val == "=>" || val == "↦") {
                return Err(error(MatchError::InvalidPattern));
            }
            if let [sequence] = expect_null_args(&alt[1], "single pattern sequence")?
                && let [pattern] = expect_null_args(sequence, "single pattern")?
                && let Ok(whole) = pattern_name(pattern)
                && !whole.as_ref().is_some_and(|name| {
                    matches!(self.txn.env.find(name), Some(ConstantInfo::Ctor(_)))
                        || (family.base.name == Name::from_components(["Bool"])
                            && matches!(name.to_display_string().as_str(), "true" | "false"))
                })
            {
                return Ok(MatchBuild {
                    direct: Some(DirectMatch {
                        body: Some(BranchBody::Syntax(&alt[3])),
                        whole,
                        fields: Vec::new(),
                    }),
                    recursive,
                    unrefined_capture: false,
                    saved: self.txn.lctx.clone(),
                    target,
                    major: major.clone(),
                    family: name.clone(),
                    parameters,
                    indices: Vec::new(),
                    generalized: Vec::new(),
                    motive_obligation: None,
                    levels: levels.clone(),
                    // Replaced by the checked body before completion.
                    recursor: major,
                    branches: std::collections::VecDeque::new(),
                    completed_minors: Vec::new(),
                    split_info: None,
                });
            }
        }
        // A constructor field used verbatim as a result index needs an actual
        // equation connecting it to the caller's index. Without that witness
        // the direct path must reject even valid captures of the original
        // index through a local alias or dependent hypothesis. Select the
        // checked-equation backend before elaborating any branch, so no source
        // expression is dropped or replayed merely because it uses that name.
        // Structural recursive roots keep their dedicated hypothesis lowering.
        if !recursive && self.match_has_field_indices(&family)? {
            return Err(error(MatchError::UnrefinedIndexPattern));
        }
        let indices = self.elimination_index_locals(&index_values)?;
        if recursive {
            let changing: HashSet<_> = indices.iter().map(|index| index.id.clone()).collect();
            for parameter in &parameters {
                if !self.elimination_reads(parameter)?.is_disjoint(&changing) {
                    return Err(error(MatchError::UnrefinedIndices));
                }
            }
        }
        // Generalizing later parameters must not rescue an ill-typed original
        // index motive (for example a captured P : Vec A n -> Type). Preserve
        // that original lambda as an ordinary checked let obligation. Its type
        // reconstruction is untrusted; both final checking engines check the
        // lambda's actual applications, including an unused ill-typed value.
        let motive_obligation = if indices.is_empty() {
            None
        } else {
            let value = self.indexed_match_motive(&target, &major, &family_type, &indices)?;
            let type_ = self
                .known_type(&value)?
                .ok_or_else(|| error(MatchError::UnsupportedFamily))?;
            Some(Typed { value, type_ })
        };
        let mut generalized = Vec::new();
        if recursive {
            self.recursive_indices(name, &parameters, &indices, false)?;
        } else {
            let mut dependencies: HashSet<_> =
                indices.iter().map(|index| index.id.clone()).collect();
            // Parameters stay fixed. Index domains, however, form a telescope:
            // a later domain may refer to preceding indices. Closing the motive
            // in family order captures those dependencies without inventing an
            // equality between a fixed expression and a constructor result.
            for value in &parameters {
                if !self.elimination_reads(value)?.is_disjoint(&dependencies) {
                    return Err(error(MatchError::UnrefinedIndices));
                }
            }
            let mut preceding = HashSet::new();
            for index in &indices {
                if self
                    .elimination_reads(&index.type_)?
                    .iter()
                    .any(|id| dependencies.contains(id) && !preceding.contains(id))
                {
                    return Err(error(MatchError::UnrefinedIndices));
                }
                preceding.insert(index.id.clone());
            }
            if parts.generalizing {
                // An ordinary, unindexed discriminant can also occur in a local's
                // type (Token n, Nat.below motive n). Generalize that dependent
                // telescope before specializing it to each constructor.
                // Well-founded matches specialize the private continuation and
                // dependent hypotheses too. Genuine source lets remain captured,
                // retaining their original values in recursive call arguments.
                let major_id = if let ExprNode::FVar { id } = major.value.node() {
                    dependencies.insert(id.clone());
                    Some(id)
                } else {
                    None
                };
                for local in self.txn.lctx.clone().decls() {
                    if local.value.is_none()
                        && local.binder_info != BinderInfo::InstImplicit
                        && major_id != Some(&local.id)
                        && !indices.iter().any(|index| index.id == local.id)
                        && !self
                            .elimination_reads(&local.type_)?
                            .is_disjoint(&dependencies)
                    {
                        dependencies.insert(local.id.clone());
                        generalized.push(local.clone());
                    }
                }
            }
        }
        let mut motive_target = if recursive {
            self.recursive_target(&target)?
        } else {
            target.clone()
        };
        for local in generalized.iter().rev() {
            self.tick()?;
            motive_target = Expr::forall_e(
                local.user_name.clone(),
                self.instantiate(&local.type_)?,
                motive_target
                    .abstract_fvar(&local.id, 0)
                    .map_err(|_| failure(SourceInferenceError::Scope))?,
                local.binder_info,
            );
        }
        let target_type = self
            .known_type(&motive_target)?
            .ok_or_else(|| error(MatchError::ExpectedInductive))?;
        let universe = self.sort_level(&Typed {
            value: motive_target.clone(),
            type_: target_type,
        })?;
        let motive = if let Some(motive) = explicit_motive {
            let ExprNode::ForallE {
                binder_name,
                binder_type,
                body,
                binder_info,
            } = motive.node()
            else {
                return Err(error(MatchError::InvalidMotive));
            };
            // Preserve the supplied binder exactly. Re-abstracting the
            // instantiated result could replace captured occurrences of the
            // discriminant too, e.g. (b : Bool) -> b = false at `false`.
            Expr::lam(
                binder_name.clone(),
                binder_type.clone(),
                body.clone(),
                *binder_info,
            )
        } else {
            self.indexed_match_motive(&motive_target, &major, &family_type, &indices)?
        };
        let motive_type = self
            .known_type(&motive)?
            .ok_or_else(|| error(MatchError::ExpectedInductive))?;
        let mut rec_levels = if rec.base.level_params == family.base.level_params {
            Vec::new()
        } else {
            vec![universe.clone()]
        };
        rec_levels.extend(levels.iter().cloned());
        let mut recursor = Typed {
            value: Expr::const_(recursor_name, rec_levels.clone()),
            type_: self.instantiate_params(&rec.base.type_, &rec.base.level_params, &rec_levels)?,
        };
        for parameter in &parameters {
            let type_ = self
                .known_type(parameter)?
                .ok_or_else(|| error(MatchError::ExpectedInductive))?;
            recursor = self.match_apply(
                recursor,
                Typed {
                    value: parameter.clone(),
                    type_,
                },
            )?;
        }
        let motive = Typed {
            value: motive,
            type_: motive_type,
        };
        recursor = if rec.num_motives == 1 {
            self.match_apply(recursor, motive)?
        } else {
            self.specialize_mutual_match(recursor, &family, &rec, motive, &motive_target, universe)?
        };
        let MatchPatterns {
            constructors: mut patterns,
            fallback,
            order,
            split_info,
            nat_offset_succ,
            nat_lit_zero,
            int_lit_zero,
            int_nat_cast: int_nat_cast_of_nat,
            int_neg_nat_cast: int_neg_nat_cast_succ,
        } = self.match_patterns(parts, name, &family.ctors, &family_type)?;
        let split_info = split_info.filter(|_| !recursive && rec.num_motives == 1);
        let fallback_position = order.len();
        let positions: HashMap<_, _> = order
            .into_iter()
            .enumerate()
            .map(|(index, constructor)| (constructor, index))
            .collect();
        let mut branches = Vec::new();
        let mut seen = HashSet::new();
        let mut minor_cursor = recursor.clone();
        for (minor_index, rule) in rec.rules.iter().enumerate() {
            self.tick()?;
            if !family.ctors.contains(&rule.ctor) || !seen.insert(rule.ctor.clone()) {
                return Err(error(MatchError::UnsupportedFamily));
            }
            let Some(ConstantInfo::Ctor(constructor)) = self.txn.env.find(&rule.ctor).cloned()
            else {
                return Err(error(MatchError::UnsupportedFamily));
            };
            if constructor.induct != *name
                || constructor.is_unsafe
                || constructor.num_params != family.num_params
                || constructor.num_fields != rule.nfields
                || constructor.base.level_params != family.base.level_params
            {
                return Err(error(MatchError::UnsupportedFamily));
            }
            let (fields, whole, body) = if let Some((fields, body)) = patterns.remove(&rule.ctor) {
                (Some(fields), None, body)
            } else if let Some((whole, syntax)) = &fallback {
                (None, whole.clone(), BranchBody::Syntax(syntax))
            } else {
                return Err(error(MatchError::MissingConstructor));
            };
            // Open the checked minor telescope in recursor order. These typed
            // placeholders only determine branch expectations; completed values
            // later rebuild the original prefix without assigning proof holes.
            let type_ = self.whnf(&minor_cursor.type_)?;
            let ExprNode::ForallE { binder_type, .. } = type_.node() else {
                return Err(error(MatchError::UnsupportedFamily));
            };
            let minor = Typed {
                value: self.hole(binder_type.clone())?,
                type_: binder_type.clone(),
            };
            minor_cursor = self.match_apply(minor_cursor, minor.clone())?;
            let position = positions
                .get(&rule.ctor)
                .copied()
                .unwrap_or(fallback_position);
            let nat_offset = nat_offset_succ && rule.ctor == Name::from_components(["Nat", "succ"]);
            let nat_lit_zero = nat_lit_zero && rule.ctor == Name::from_components(["Nat", "zero"]);
            let int_lit_zero = int_lit_zero && rule.ctor == Name::from_components(["Nat", "zero"]);
            let int_nat_cast =
                int_nat_cast_of_nat && rule.ctor == Name::from_components(["Int", "ofNat"]);
            let int_neg_nat_cast =
                int_neg_nat_cast_succ && rule.ctor == Name::from_components(["Int", "negSucc"]);
            branches.push((
                position,
                Branch {
                    constructor,
                    fields,
                    whole,
                    body,
                    minor: minor_index,
                    minor_type: minor.type_,
                    nat_offset,
                    nat_lit_zero,
                    int_lit_zero,
                    int_nat_cast,
                    int_neg_nat_cast,
                },
            ));
        }
        branches.sort_by_key(|(position, _)| *position);
        let branches = branches.into_iter().map(|(_, branch)| branch).collect();
        Ok(MatchBuild {
            direct: None,
            recursive,
            unrefined_capture: false,
            saved: self.txn.lctx.clone(),
            target,
            major,
            family: name.clone(),
            parameters,
            indices,
            generalized,
            motive_obligation,
            levels: levels.clone(),
            recursor,
            branches,
            completed_minors: vec![None; rec.rules.len()],
            split_info,
        })
    }

    /// Reuse a checked constructor established by an earlier matrix split.
    /// A repeated field from named/positional layouts and a column bound to a
    /// refined family index both carry that fact in the local context. An
    /// ordinary user-written constructor scrutinee still requires coverage.
    fn known_matrix_constructor<'a>(
        &mut self,
        parts: MatchParts<'a>,
        major: &Typed,
        expected: Option<&Expr>,
    ) -> Result<Option<MatchBuild<'a>>, NatDefinitionElabError> {
        if !parts.generated
            || parts.equation.is_some()
            || parts.conditional.is_some()
            || parts.nested_anonymous.is_some()
        {
            return Ok(None);
        }
        let Syntax::Ident { val, .. } = parts.discriminant else {
            return Ok(None);
        };
        let ExprNode::FVar { id } = major.value.node() else {
            return Ok(None);
        };
        if !self.matrix_shared_columns.contains(val) && !self.matrix_refined_indices.contains(id) {
            return Ok(None);
        }
        let Some(mut value) = self.txn.lctx.find(id).and_then(|local| local.value.clone()) else {
            return Ok(None);
        };
        let mut visited = HashSet::new();
        while let ExprNode::FVar { id } = value.node() {
            self.tick()?;
            if !visited.insert(id.clone()) {
                return Err(error(MatchError::InvalidPattern));
            }
            let Some(next) = self.txn.lctx.find(id).and_then(|local| local.value.clone()) else {
                return Ok(None);
            };
            value = next;
        }
        // Read the constructor the earlier checked branch installed, without whnf or delta.
        let mut head = &value;
        let mut arguments = Vec::new();
        while let ExprNode::App { f, a } = head.node() {
            self.tick()?;
            arguments.push(a.clone());
            head = f;
        }
        arguments.reverse();
        let ExprNode::Const { name, .. } = head.node() else {
            return Ok(None);
        };
        let Some(ConstantInfo::Ctor(constructor)) = self.txn.env.find(name).cloned() else {
            return Ok(None);
        };
        let Some(ConstantInfo::Induct(family)) = self.txn.env.find(&constructor.induct).cloned()
        else {
            return Err(error(MatchError::UnsupportedFamily));
        };
        let patterns =
            self.match_patterns(parts, &constructor.induct, &family.ctors, &major.type_)?;
        let (names, whole, body) = match patterns.constructors.get(name) {
            Some((names, body)) => (Some(names), None, body.clone()),
            None => match patterns.fallback {
                Some((whole, syntax)) => (None, whole, BranchBody::Syntax(syntax)),
                None => return Err(error(MatchError::MissingConstructor)),
            },
        };
        if arguments.len() != constructor.num_params as usize + constructor.num_fields as usize {
            return Err(error(MatchError::WrongArity));
        }
        let mut applied = Typed {
            value: head.clone(),
            type_: self
                .known_type(head)?
                .ok_or_else(|| error(MatchError::UnsupportedFamily))?,
        };
        let mut fields = Vec::new();
        for (index, value) in arguments.into_iter().enumerate() {
            self.tick()?;
            let argument = Typed {
                type_: self
                    .known_type(&value)?
                    .ok_or_else(|| error(MatchError::UnsupportedFamily))?,
                value,
            };
            if index >= constructor.num_params as usize {
                let name = names
                    .and_then(|names| names.get(index - constructor.num_params as usize))
                    .and_then(Clone::clone)
                    .unwrap_or_else(Name::anonymous);
                fields.push((name, argument.clone()));
            }
            applied = self.match_apply(applied, argument)?;
        }
        self.constrain_type(&applied.type_, &major.type_)?;
        let target = match expected {
            Some(expected) => expected.clone(),
            None => {
                let sort = self.type_expected()?;
                self.hole(sort)?
            }
        };
        Ok(Some(MatchBuild {
            direct: Some(DirectMatch {
                body: Some(body),
                whole,
                fields,
            }),
            recursive: false,
            unrefined_capture: false,
            saved: self.txn.lctx.clone(),
            target,
            major: major.clone(),
            family: constructor.induct,
            parameters: Vec::new(),
            indices: Vec::new(),
            generalized: Vec::new(),
            motive_obligation: None,
            levels: Vec::new(),
            recursor: major.clone(),
            branches: std::collections::VecDeque::new(),
            completed_minors: Vec::new(),
            split_info: None,
        }))
    }

    /// One pattern parser serves ordinary and equation-refining matches. Syntax
    /// is borrowed from the original source; no generated tactic script or
    /// reparsing can erase a branch's annotations, references, or provenance.
    /// Read only admitted constructor signatures. A bound result index in the
    /// innermost field slots denotes a field, while the higher slots are fixed
    /// parameters. Compound indices are not assumed injective by this test.
    pub(super) fn match_has_field_indices(
        &mut self,
        family: &fln_env::constants::InductiveVal,
    ) -> Result<bool, NatDefinitionElabError> {
        if family.num_indices == 0 {
            return Ok(false);
        }
        for name in &family.ctors {
            self.tick()?;
            let Some(ConstantInfo::Ctor(constructor)) = self.txn.env.find(name).cloned() else {
                return Err(error(MatchError::UnsupportedFamily));
            };
            if constructor.induct != family.base.name || constructor.num_params != family.num_params
            {
                return Err(error(MatchError::UnsupportedFamily));
            }
            let mut result = &constructor.base.type_;
            for _ in 0..u64::from(constructor.num_params) + u64::from(constructor.num_fields) {
                self.tick()?;
                let ExprNode::ForallE { body, .. } = result.node() else {
                    return Err(error(MatchError::UnsupportedFamily));
                };
                result = body;
            }
            for _ in 0..family.num_indices {
                self.tick()?;
                let ExprNode::App { f, a } = result.node() else {
                    return Err(error(MatchError::UnsupportedFamily));
                };
                if matches!(a.node(), ExprNode::BVar { idx } if *idx < constructor.num_fields) {
                    return Ok(true);
                }
                result = f;
            }
        }
        Ok(false)
    }

    pub(super) fn match_patterns<'a>(
        &mut self,
        parts: MatchParts<'a>,
        name: &Name,
        constructors: &[Name],
        family_type: &Expr,
    ) -> Result<MatchPatterns<'a>, NatDefinitionElabError> {
        let mut patterns = HashMap::new();
        if let Some(conditional) = parts.conditional {
            let (no, yes, fields) = if name == &Name::from_components(["Bool"]) {
                ("false", "true", vec![])
            } else if name == &Name::from_components(["Decidable"]) {
                ("isFalse", "isTrue", vec![conditional.binding.cloned()])
            } else {
                return Err(error(MatchError::ExpectedCondition));
            };
            let no = Name::str(name.clone(), no);
            let yes = Name::str(name.clone(), yes);
            if constructors.len() != 2
                || !constructors.contains(&no)
                || !constructors.contains(&yes)
            {
                return Err(error(MatchError::UnsupportedFamily));
            }
            let order = vec![yes.clone(), no.clone()];
            patterns.insert(no, (fields.clone(), BranchBody::Syntax(conditional.no)));
            patterns.insert(yes, (fields, BranchBody::Syntax(conditional.yes)));
            return Ok(MatchPatterns {
                constructors: patterns,
                fallback: None,
                order,
                split_info: None,
                nat_offset_succ: false,
                nat_lit_zero: false,
                int_lit_zero: false,
                int_nat_cast: false,
                int_neg_nat_cast: false,
            });
        }
        if let Some(nested) = parts.nested_anonymous {
            let only = match constructors {
                [only] => {
                    self.require_private_member_access(only)?;
                    only.clone()
                }
                [] => {
                    return Err(failure(SourceInferenceError::AnonymousCtor(
                        anonymous_ctor::AnonymousCtorError::NoConstructors,
                    )));
                }
                _ => {
                    return Err(failure(SourceInferenceError::AnonymousCtor(
                        anonymous_ctor::AnonymousCtorError::ManyConstructors,
                    )));
                }
            };
            let Some(ConstantInfo::Ctor(constructor)) = self.txn.env.find(&only).cloned() else {
                return Err(error(MatchError::UnsupportedFamily));
            };
            let (fields, body) = self.match_anonymous_pattern_branch(
                &constructor,
                name,
                nested.fields,
                nested.body,
                nested.depth,
                parts.generalizing,
                parts.generated,
            )?;
            patterns.insert(only.clone(), (fields, body));
            return Ok(MatchPatterns {
                constructors: patterns,
                fallback: None,
                order: vec![only],
                split_info: None,
                nat_offset_succ: false,
                nat_lit_zero: false,
                int_lit_zero: false,
                int_nat_cast: false,
                int_neg_nat_cast: false,
            });
        }
        let mut fallback = None;
        let mut order = Vec::new();
        let mut nat_offset_succ = false;
        let mut nat_lit_zero = false;
        let mut int_lit_zero = false;
        let mut int_nat_cast = false;
        let mut int_neg_nat_cast = false;
        let offset_succ_head =
            patterns::identifier(Name::from_components(["_root_", "Nat", "succ"]));
        let lit_zero_head = patterns::identifier(Name::from_components(["_root_", "Nat", "zero"]));
        let int_of_nat_head =
            patterns::identifier(Name::from_components(["_root_", "Int", "ofNat"]));
        let int_neg_succ_head =
            patterns::identifier(Name::from_components(["_root_", "Int", "negSucc"]));
        for (index, syntax) in parts.alternatives.iter().enumerate() {
            self.tick()?;
            let alt = expect_node(
                syntax,
                &parser_kind(&["Term", "matchAlt"]),
                4,
                "match alternative",
            )?;
            expect_atom(&alt[0], "|", "alternative separator")?;
            if !matches!(&alt[2], Syntax::Atom { val, .. } if val == "=>" || val == "↦") {
                return Err(error(MatchError::InvalidPattern));
            }
            let [sequence] = expect_null_args(&alt[1], "single pattern sequence")? else {
                return Err(error(MatchError::InvalidPattern));
            };
            let [pattern] = expect_null_args(sequence, "single pattern")? else {
                return Err(error(MatchError::InvalidPattern));
            };
            let (head, arguments, layouts) = if let Syntax::Node { kind, args, .. } = pattern
                && kind == &parser_kind(&["Term", "flnOffsetSucc"])
                && args.len() == 1
            {
                nat_offset_succ = true;
                (&offset_succ_head, &args[..1], None)
            } else if let Syntax::Node { kind, args, .. } = pattern
                && kind == &parser_kind(&["Term", "flnLitZero"])
                && args.is_empty()
            {
                nat_lit_zero = true;
                (&lit_zero_head, &[][..], None)
            } else if let Syntax::Node { kind, args, .. } = pattern
                && kind == &parser_kind(&["Term", "flnIntLitZero"])
                && args.is_empty()
            {
                int_lit_zero = true;
                (&lit_zero_head, &[][..], None)
            } else if let Syntax::Node { kind, args, .. } = pattern
                && kind == &parser_kind(&["Term", "flnIntNatCast"])
                && args.len() == 1
            {
                int_nat_cast = true;
                (&int_of_nat_head, &args[..1], None)
            } else if let Syntax::Node { kind, args, .. } = pattern
                && kind == &parser_kind(&["Term", "flnIntNegNatCast"])
                && args.len() == 1
            {
                int_neg_nat_cast = true;
                (&int_neg_succ_head, &args[..1], None)
            } else if let Syntax::Node { kind, args, .. } = pattern
                && kind == &parser_kind(&["Term", "matrixCtorPattern"])
            {
                if !parts.generated {
                    return Err(error(MatchError::InvalidPattern));
                }
                let [head, layouts] = args.as_slice() else {
                    return Err(error(MatchError::InvalidPattern));
                };
                (
                    head,
                    &[][..],
                    Some(expect_null_args(layouts, "constructor row layouts")?),
                )
            } else if let Syntax::Node { kind, args, .. } = pattern
                && kind == &parser_kind(&["Term", "app"])
            {
                let [head, args] = args.as_slice() else {
                    return Err(error(MatchError::InvalidPattern));
                };
                (head, expect_null_args(args, "pattern fields")?, None)
            } else {
                (pattern, &[][..], None)
            };
            let constructor_name = if head == &patterns::anonymous_head() {
                // `⟨…⟩` names the family's only constructor (`elabAnonymousCtor`).
                match constructors {
                    [only] => {
                        self.require_private_member_access(only)?;
                        Some(only.clone())
                    }
                    [] => {
                        return Err(failure(SourceInferenceError::AnonymousCtor(
                            anonymous_ctor::AnonymousCtorError::NoConstructors,
                        )));
                    }
                    _ => {
                        return Err(failure(SourceInferenceError::AnonymousCtor(
                            anonymous_ctor::AnonymousCtorError::ManyConstructors,
                        )));
                    }
                }
            } else if let Syntax::Node { kind, .. } = head
                && kind == &parser_kind(&["Term", "dotIdent"])
            {
                let fields = expect_node(head, kind, 2, "relative constructor")?;
                expect_atom(&fields[0], ".", "relative constructor prefix")?;
                let Syntax::Ident { val, .. } = &fields[1] else {
                    return Err(error(MatchError::InvalidPattern));
                };
                let written = self.source_scope.user_name(name).append_core(val);
                let actual = constructors
                    .iter()
                    .find(|constructor| self.source_scope.user_name(constructor) == written)
                    .cloned()
                    .unwrap_or(written);
                self.require_private_member_access(&actual)?;
                Some(actual)
            } else if let Syntax::Ident { val, .. } = head {
                let resolved = if name == &Name::from_components(["Bool"])
                    && matches!(val.to_display_string().as_str(), "true" | "false")
                {
                    name.append_core(val)
                } else {
                    self.resolve_source_name(val)?
                        .unwrap_or_else(|| val.clone())
                };
                if matches!(self.txn.env.find(&resolved), Some(ConstantInfo::Ctor(_))) {
                    Some(resolved)
                } else {
                    None
                }
            } else {
                None
            };
            if let Some(constructor_name) = constructor_name {
                if !constructors.contains(&constructor_name) {
                    return Err(error(MatchError::InvalidPattern));
                }
                // Observe the actual member selected in the scrutinee's family.
                // Synthetic matrix rows have no written constructor occurrence.
                if self.references.is_some() && !parts.generated {
                    self.record_constant_use(head, &constructor_name)?;
                }
                // Explicit constructor parameters, which only a promoted index has,
                // take a written argument each; the pin makes them inaccessible
                // (`isNextArgAccessible`, vendored Lean/Elab/PatternVar.lean:178-188),
                // so only `_` may stand there, and the fields follow them. A match
                // the pattern-matrix compiler generated names every column with an
                // unspellable numeric name; dropped here, that column is bound by
                // nothing, and an alias of it is refused (`inaccessible_columns`).
                let Some(ConstantInfo::Ctor(constructor)) =
                    self.txn.env.find(&constructor_name).cloned()
                else {
                    return Err(error(MatchError::UnsupportedFamily));
                };
                if head == &patterns::anonymous_head() && layouts.is_none() {
                    let explicit = anonymous_ctor::explicit_fields(&constructor)?;
                    if arguments.len() > explicit
                        && explicit >= 1
                        && !(explicit == 1
                            && single_explicit_field_head(&constructor) == Some(name))
                    {
                        let (fields, body) = self.match_anonymous_pattern_branch(
                            &constructor,
                            name,
                            arguments,
                            &alt[3],
                            0,
                            parts.generalizing,
                            parts.generated,
                        )?;
                        order.push(constructor_name.clone());
                        if patterns.insert(constructor_name, (fields, body)).is_some() {
                            return Err(error(MatchError::DuplicateConstructor));
                        }
                        continue;
                    }
                }
                let parameters = constructor.num_params as usize;
                let mut fields = Vec::new();
                let shared = layouts.is_some()
                    || parts.generated
                        && matches!(parts.discriminant, Syntax::Ident { val, .. }
                            if self.matrix_shared_columns.contains(val));
                let layouts = match layouts {
                    Some(layouts) => {
                        if layouts.is_empty() {
                            return Err(error(MatchError::InvalidPattern));
                        }
                        layouts
                            .iter()
                            .map(|layout| {
                                if layout.kind()
                                    == Some(&parser_kind(&["Term", "matrixRecordLayout"]))
                                {
                                    let [arguments, annotation] = expect_node(
                                        layout,
                                        &parser_kind(&["Term", "matrixRecordLayout"]),
                                        2,
                                        "record row layout",
                                    )?
                                    else {
                                        return Err(error(MatchError::InvalidPattern));
                                    };
                                    let annotation = match expect_null_args(
                                        annotation,
                                        "record row annotation",
                                    )? {
                                        [] => None,
                                        [annotation] => Some(annotation),
                                        _ => return Err(error(MatchError::InvalidPattern)),
                                    };
                                    Ok((
                                        expect_null_args(arguments, "record row arguments")?,
                                        annotation,
                                        true,
                                    ))
                                } else {
                                    Ok((
                                        expect_null_args(layout, "constructor row layout")?,
                                        None,
                                        false,
                                    ))
                                }
                            })
                            .collect::<Result<Vec<_>, _>>()?
                    }
                    None => vec![(arguments, None, false)],
                };
                for (layout, annotation, record) in layouts {
                    self.tick()?;
                    if record {
                        if let Some(annotation) = annotation {
                            let actual = self.term(parts.discriminant, None)?.type_;
                            let annotated = self.type_term(annotation)?;
                            self.constrain(&actual, &annotated)?;
                            self.flush(false)?;
                        }
                        self.bind_record_pattern_layout(
                            family_type,
                            &constructor,
                            layout,
                            &mut fields,
                        )?;
                        continue;
                    }
                    let arguments: Vec<_> = layout.iter().collect();
                    let normalized =
                        patterns::arguments::normalize(self, &arguments, &constructor)?;
                    // Allocate only after walking the actual, budgeted telescope. Imported
                    // constructor metadata alone is not an allocation bound.
                    if fields.is_empty() {
                        fields.resize(normalized.len(), None);
                    }
                    for (index, argument) in normalized.into_iter().enumerate() {
                        self.tick()?;
                        let Some(name) = argument.map(pattern_name).transpose()?.flatten() else {
                            continue;
                        };
                        if shared
                            && name.parent().is_anonymous()
                            && matches!(name.leaf_view(), LeafView::Num(_))
                        {
                            self.matrix_shared_columns.insert(name.clone());
                        }
                        if index < parameters && parts.generated {
                            self.inaccessible_columns.insert(name.clone());
                        }
                        match &fields[index] {
                            None => fields[index] = Some(name),
                            Some(previous) if previous == &name => {}
                            Some(previous) if parts.generated => {
                                // Symbolic columns from different row layouts select this
                                // same checked field. A user identifier never enters this map.
                                let generated = |name: &Name| {
                                    name.parent().is_anonymous()
                                        && matches!(name.leaf_view(), LeafView::Num(_))
                                };
                                if !generated(previous) || !generated(&name) {
                                    return Err(error(MatchError::InvalidPattern));
                                }
                                if let Some(old) =
                                    self.matrix_field_aliases.insert(name, previous.clone())
                                    && old != *previous
                                {
                                    return Err(error(MatchError::InvalidPattern));
                                }
                            }
                            Some(_) => return Err(error(MatchError::DuplicateVariable)),
                        }
                    }
                }
                let inaccessible = |field: &Option<Name>| match field {
                    None => true,
                    Some(name) => {
                        parts.generated
                            && name.parent().is_anonymous()
                            && matches!(name.leaf_view(), LeafView::Num(_))
                    }
                };
                if !fields[..parameters].iter().all(inaccessible) {
                    return Err(error(MatchError::InaccessibleParameter));
                }
                // A generated column dropped here binds nothing; remember it, so a
                // source alias of it is refused as the pin refuses it.
                for column in fields.drain(..parameters).flatten() {
                    self.inaccessible_columns.insert(column);
                }
                let mut names = HashSet::new();
                if fields
                    .iter()
                    .flatten()
                    .any(|field| !names.insert(field.clone()))
                {
                    return Err(error(MatchError::DuplicateVariable));
                }
                order.push(constructor_name.clone());
                if patterns
                    .insert(constructor_name, (fields, BranchBody::Syntax(&alt[3])))
                    .is_some()
                {
                    return Err(error(MatchError::DuplicateConstructor));
                }
            } else {
                if !arguments.is_empty()
                    || layouts.is_some()
                    || index + 1 != parts.alternatives.len()
                    || fallback.is_some()
                {
                    return Err(error(MatchError::InvalidPattern));
                }
                fallback = Some((pattern_name(head)?, &alt[3]));
            }
        }
        // Do not silently discard a written branch: even an unreachable bad
        // term must not vanish before checking. Redundant catch-alls are a
        // visible unsupported pattern in this exhaustive, disjoint profile.
        if fallback.is_some() && patterns.len() == constructors.len() {
            if parts.generated {
                fallback = None;
            } else {
                return Err(error(MatchError::DuplicateConstructor));
            }
        }
        let is_nested_matrix = |mut syntax: &Syntax| -> bool {
            let alias_kind = parser_kind(&["Term", "matrixAlias"]);
            let matrix_kind = parser_kind(&["Term", "matchMatrix"]);
            while let Syntax::Node { kind, args, .. } = syntax {
                if kind == &matrix_kind {
                    return true;
                }
                if kind == &alias_kind && args.len() == 3 {
                    syntax = &args[2];
                } else {
                    break;
                }
            }
            false
        };
        let flat_nat_literal_match = (nat_lit_zero || nat_offset_succ)
            && fallback.is_none()
            && patterns.len() == constructors.len()
            && order.len() == constructors.len()
            && patterns.values().all(|(_, body)| match body {
                BranchBody::Syntax(syn) => !is_nested_matrix(syn),
                BranchBody::NestedAnonymous { .. } => false,
            });
        let split_info =
            ((!parts.generated || flat_nat_literal_match) && fallback.is_none()).then(|| {
                let cleaned: Vec<(&Name, Vec<Option<Name>>)> = order
                    .iter()
                    .map(|constructor| {
                        let fields = patterns[constructor]
                            .0
                            .iter()
                            .map(|field| {
                                field.clone().filter(|name| {
                                    !(name.parent().is_anonymous()
                                        && matches!(name.leaf_view(), LeafView::Num(_)))
                                })
                            })
                            .collect();
                        (constructor, fields)
                    })
                    .collect();
                split_info::encode(
                    cleaned
                        .iter()
                        .map(|(constructor, fields)| (*constructor, fields.as_slice())),
                )
            });
        Ok(MatchPatterns {
            constructors: patterns,
            fallback,
            order,
            split_info,
            nat_offset_succ,
            nat_lit_zero,
            int_lit_zero,
            int_nat_cast,
            int_neg_nat_cast,
        })
    }

    /// Recursion belongs to the admitted constructor's uninstantiated signature.
    /// A parameter instantiated with this same family is still payload data, not
    /// a recursive child (for example the head of List (List Nat)). Counting
    /// occurrences after parameter substitution invents nonexistent hypotheses.
    pub(super) fn constructor_recursive_fields(
        &mut self,
        constructor: &ConstructorVal,
    ) -> Result<Vec<bool>, NatDefinitionElabError> {
        let Some(ConstantInfo::Induct(family)) = self.txn.env.find(&constructor.induct) else {
            return Err(error(MatchError::UnsupportedFamily));
        };
        let families = family.all.clone();
        // In a nested family a field that mentions the family other than at its head is a
        // nested occurrence (`List T`): the recursor gives it an auxiliary hypothesis too.
        let nested = family.num_nested != 0;
        let mut telescope = constructor.base.type_.clone();
        for _ in 0..constructor.num_params {
            self.tick()?;
            let ExprNode::ForallE { body, .. } = telescope.node() else {
                return Err(error(MatchError::UnsupportedFamily));
            };
            telescope = body.clone();
        }
        let mut flags = Vec::new();
        for _ in 0..constructor.num_fields {
            self.tick()?;
            let ExprNode::ForallE {
                binder_type, body, ..
            } = telescope.node()
            else {
                return Err(error(MatchError::UnsupportedFamily));
            };
            let domain = self.whnf(binder_type)?;
            let mut head = &domain;
            // The admitted signature owns positivity. Count one hypothesis
            // for a function-valued child, not one per function argument.
            while let ExprNode::ForallE { body, .. } = head.node() {
                self.tick()?;
                head = body;
            }
            while let ExprNode::App { f, .. } = head.node() {
                self.tick()?;
                head = f;
            }
            let mut recursive =
                matches!(head.node(), ExprNode::Const { name, .. } if families.contains(name));
            if !recursive {
                let mut pending = vec![&domain];
                let mut seen = HashSet::new();
                while let Some(expr) = pending.pop() {
                    self.tick()?;
                    if !seen.insert(expr.allocation_identity()) {
                        continue;
                    }
                    match expr.node() {
                        ExprNode::Const { name, .. } if families.contains(name) && nested => {
                            recursive = true;
                            break;
                        }
                        ExprNode::Const { name, .. } if families.contains(name) => {
                            return Err(error(MatchError::UnsupportedFamily));
                        }
                        ExprNode::App { f, a } => {
                            pending.push(a);
                            pending.push(f);
                        }
                        ExprNode::Lam {
                            binder_type, body, ..
                        }
                        | ExprNode::ForallE {
                            binder_type, body, ..
                        } => {
                            pending.push(body);
                            pending.push(binder_type);
                        }
                        ExprNode::LetE {
                            type_, value, body, ..
                        } => {
                            pending.push(body);
                            pending.push(value);
                            pending.push(type_);
                        }
                        ExprNode::MData { expr, .. } | ExprNode::Proj { expr, .. } => {
                            pending.push(expr)
                        }
                        _ => {}
                    }
                }
            }
            flags.push(recursive);
            telescope = body.clone();
        }
        Ok(flags)
    }

    pub(super) fn next_match_branch<'a>(
        &mut self,
        state: &mut MatchBuild<'a>,
    ) -> Result<MatchStep<'a>, NatDefinitionElabError> {
        self.txn.lctx = state.saved.clone();
        if let Some(direct) = &mut state.direct {
            let Some(body) = direct.body.take() else {
                return Ok(MatchStep::Complete(
                    self.finish_term(state.recursor.clone(), Some(&state.target))?,
                ));
            };
            // Bind even a wildcard: the original value and its type remain in
            // the core term, so an unused malformed argument cannot disappear.
            let id = FVarId(self.fresh_name()?);
            self.txn.lctx.add_let(
                id.clone(),
                direct.whole.clone().unwrap_or_else(Name::anonymous),
                state.major.type_.clone(),
                state.major.value.clone(),
            );
            if matches!(state.major.value.node(), ExprNode::FVar { .. }) {
                self.matrix_aliases
                    .insert(id.clone(), state.major.value.clone());
            }
            let mut locals = vec![self.txn.lctx.find(&id).expect("whole-match binder").clone()];
            for (name, field) in &direct.fields {
                self.tick()?;
                let id = FVarId(self.fresh_name()?);
                self.txn.lctx.add_let(
                    id.clone(),
                    name.clone(),
                    field.type_.clone(),
                    field.value.clone(),
                );
                if matches!(field.value.node(), ExprNode::FVar { .. }) {
                    self.matrix_aliases.insert(id.clone(), field.value.clone());
                }
                locals.push(
                    self.txn
                        .lctx
                        .find(&id)
                        .expect("repeated matrix field")
                        .clone(),
                );
            }
            self.bind_record_matrix_projections(&mut locals)?;
            let binders = BranchBinders {
                unrefined: HashSet::new(),
                hypotheses: Vec::new(),
                locals,
                type_: state.target.clone(),
                minor: None,
                source_target: None,
                specializations: Vec::new(),
            };
            return Ok(match body {
                BranchBody::Syntax(syntax) => MatchStep::Branch {
                    syntax,
                    expected: state.target.clone(),
                    binders,
                },
                BranchBody::NestedAnonymous {
                    rest_name,
                    nested,
                    generalizing,
                } => {
                    let rest = binders
                        .locals
                        .iter()
                        .rev()
                        .find(|local| local.user_name == rest_name)
                        .ok_or_else(|| error(MatchError::InvalidPattern))?;
                    let major = Typed {
                        value: Expr::fvar(rest.id.clone()),
                        type_: rest.type_.clone(),
                    };
                    MatchStep::NestedAnonymous {
                        major,
                        nested,
                        generalizing,
                        expected: state.target.clone(),
                        binders,
                    }
                }
            });
        }
        let Some(branch) = state.branches.pop_front() else {
            if state.unrefined_capture {
                return Err(error(MatchError::UnrefinedIndexPattern));
            }
            let mut result = state.recursor.clone();
            for minor in std::mem::take(&mut state.completed_minors) {
                let minor = minor.ok_or_else(|| error(MatchError::MissingConstructor))?;
                result = self.match_apply(result, minor)?;
            }
            for index in &state.indices {
                result = self.match_apply(
                    result,
                    Typed {
                        value: Expr::fvar(index.id.clone()),
                        type_: index.type_.clone(),
                    },
                )?;
            }
            result = self.match_apply(result, state.major.clone())?;
            for local in &state.generalized {
                let type_ = self.instantiate(&local.type_)?;
                result = self.match_apply(
                    result,
                    Typed {
                        value: Expr::fvar(local.id.clone()),
                        type_,
                    },
                )?;
            }
            if state.recursive {
                for argument in self.recursive_arguments() {
                    let type_ = self
                        .known_type(&argument)?
                        .ok_or_else(|| error(MatchError::UnsupportedFamily))?;
                    result = self.match_apply(
                        result,
                        Typed {
                            value: argument,
                            type_,
                        },
                    )?;
                }
            }
            if let Some(info) = &state.split_info {
                result.value = Expr::mdata(info.clone(), result.value);
            } else {
                let mut data = KVMap::new();
                data.insert(
                    split_info::compiled_match_key(),
                    fln_core::options::DataValue::OfBool(true),
                );
                result.value = Expr::mdata(data, result.value);
            }
            if let Some(obligation) = &state.motive_obligation {
                result.value = Expr::let_e(
                    Name::anonymous(),
                    obligation.type_.clone(),
                    obligation.value.clone(),
                    result.value,
                    false,
                );
            }
            return Ok(MatchStep::Complete(
                self.finish_term(result, Some(&state.target))?,
            ));
        };
        if state.recursive {
            self.recursive_branch_context()?;
        }
        if branch.constructor.num_fields > 256 {
            return Err(failure(SourceInferenceError::ResourceLimit));
        }
        let minor_type = self.instantiate(&branch.minor_type)?;
        let mut target = minor_type.clone();
        let mut locals = Vec::new();
        let mut constructor =
            Expr::const_(branch.constructor.base.name.clone(), state.levels.clone());
        for parameter in &state.parameters {
            constructor = Expr::app(constructor, parameter.clone());
        }
        let mut recursive_fields = Vec::new();
        let mut consumed = 0;
        for recursive_field in self.constructor_recursive_fields(&branch.constructor)? {
            self.tick()?;
            target = self.whnf(&target)?;
            let ExprNode::ForallE {
                binder_name,
                binder_type,
                binder_info,
                body,
                ..
            } = target.node()
            else {
                return Err(error(MatchError::UnsupportedFamily));
            };
            let name = if let Some(fields) = &branch.fields {
                let field = fields
                    .get(consumed)
                    .ok_or_else(|| error(MatchError::WrongArity))?;
                consumed += 1;
                field.clone().unwrap_or_else(Name::anonymous)
            } else {
                Name::anonymous()
            };
            let id = FVarId(self.fresh_name()?);
            if branch.fields.is_some()
                && (name.is_anonymous()
                    || matches!(name.leaf_view(), fln_core::name::LeafView::Num(_)))
            {
                // A constructor wildcard (or internal matrix projection root) has the
                // field's inaccessible name in the goal display. Keep the actual local unnameable.
                self.trace_hygienic_name(&id, binder_name);
            }
            if recursive_field {
                recursive_fields.push(id.clone());
            }
            let field_type = self.head_beta(binder_type.clone())?;
            self.txn
                .lctx
                .add_param(id.clone(), name, field_type, *binder_info);
            locals.push(self.txn.lctx.find(&id).expect("branch binder").clone());
            let argument = Expr::fvar(id);
            constructor = Expr::app(constructor, argument.clone());
            target = self.substitute(body, &argument)?;
        }
        if branch
            .fields
            .as_ref()
            .is_some_and(|fields| fields.len() != consumed)
        {
            return Err(error(MatchError::WrongArity));
        }
        let mut unrefined = HashSet::new();
        if !state.indices.is_empty() {
            let constructor_type = self
                .known_type(&constructor)?
                .ok_or_else(|| error(MatchError::UnsupportedFamily))?;
            for (original, index) in state.indices.iter().zip(self.elimination_result_indices(
                &constructor_type,
                &state.family,
                state.parameters.len(),
                state.indices.len(),
            )?) {
                let index = self.whnf(&index)?;
                // No equation relates this fresh field to the outer index.
                // Preserve that boundary by checking what the elaborated branch
                // actually captures, instead of refusing every branch of the
                // family (which also blocked correctly refined recursion).
                if let ExprNode::FVar { id } = index.node()
                    && locals.iter().any(|local| &local.id == id)
                {
                    unrefined.insert(original.id.clone());
                }
            }
        }
        // Recursion hypotheses are actual recursor arguments, but ordinary
        // match syntax does not expose them as names to its branch program.
        let mut hypotheses = Vec::new();
        for field in recursive_fields {
            self.tick()?;
            target = self.whnf(&target)?;
            let ExprNode::ForallE {
                binder_type,
                binder_info,
                body,
                ..
            } = target.node()
            else {
                return Err(error(MatchError::UnsupportedFamily));
            };
            let id = FVarId(self.fresh_name()?);
            hypotheses.push((field, id.clone()));
            locals.push(LocalDecl {
                id: id.clone(),
                user_name: Name::anonymous(),
                type_: binder_type.clone(),
                value: None,
                binder_info: *binder_info,
                index: self.txn.lctx.len(),
            });
            target = self.substitute(body, &Expr::fvar(id))?;
        }
        if state.recursive {
            // Lower applications while local aliases and dependent function
            // arguments are still open, even in a single-column root match.
            // The same private registration used by matrices hides these
            // hypotheses from ordinary proof and instance search.
            self.register_matrix_hypotheses(&mut locals, &hypotheses)?;
        }
        let mut specializations = if state.recursive {
            let constructor_type = self
                .known_type(&constructor)?
                .ok_or_else(|| error(MatchError::UnsupportedFamily))?;
            self.recursive_branch_specializations(&mut locals, &constructor, &constructor_type)?
        } else {
            Vec::new()
        };
        let nat_offset_pred = if branch.nat_offset {
            match constructor.node() {
                ExprNode::App { f, a: pred }
                    if matches!(
                        f.node(),
                        ExprNode::Const { name, levels }
                            if *name == Name::from_components(["Nat", "succ"])
                                && levels.is_empty()
                    ) =>
                {
                    Some(pred.clone())
                }
                _ => None,
            }
        } else {
            None
        };
        let synthetic_major = matches!(
            state.major.value.node(),
            ExprNode::FVar { id }
                if state.saved.find(id).is_some_and(|local| {
                    local.user_name.parent().is_anonymous()
                        && matches!(local.user_name.leaf_view(), LeafView::Num(_))
                        && !self.is_matrix_input_column(&local.user_name)
                })
        );
        let fold_nat_offset = synthetic_major && (branch.nat_offset || branch.nat_lit_zero);
        let offset_ctor = if branch.nat_offset {
            self.nat_add_one_expr(&constructor)
        } else if branch.nat_lit_zero {
            self.nat_zero_expr()
        } else if branch.int_nat_cast {
            self.int_nat_cast_expr(&constructor)
        } else if branch.int_neg_nat_cast {
            self.int_neg_nat_cast_expr(&constructor)
        } else {
            None
        };
        let mut int_lit_zero_pairs = Vec::new();
        if branch.int_lit_zero
            && let Some(int_zero) = self.int_zero_expr()
        {
            let int_of_nat = Expr::app(
                Expr::const_(Name::from_components(["Int", "ofNat"]), Vec::new()),
                constructor.clone(),
            );
            if let Some(nat_cast) = self.int_nat_cast_expr(&int_of_nat) {
                int_lit_zero_pairs.push((nat_cast, int_zero.clone()));
            }
            int_lit_zero_pairs.push((int_of_nat, int_zero));
        }
        if let Some(whole) = branch.whole {
            let id = FVarId(self.fresh_name()?);
            let type_ = self
                .known_type(&constructor)?
                .ok_or_else(|| error(MatchError::UnsupportedFamily))?;
            self.txn.lctx.add_let(
                id.clone(),
                whole,
                type_,
                offset_ctor.clone().unwrap_or_else(|| constructor.clone()),
            );
            locals.push(
                self.txn
                    .lctx
                    .find(&id)
                    .expect("whole-pattern binder")
                    .clone(),
            );
        }
        for local in &state.generalized {
            self.tick()?;
            target = self.whnf(&target)?;
            let ExprNode::ForallE {
                binder_type,
                body,
                binder_info,
                ..
            } = target.node()
            else {
                return Err(error(MatchError::UnsupportedFamily));
            };
            let mut binder_type = if fold_nat_offset {
                self.fold_nat_offset_expr(binder_type, &constructor, nat_offset_pred.as_ref())?
            } else {
                binder_type.clone()
            };
            if let Some(ref offset_ctor) = offset_ctor {
                binder_type = self.replace_exact_expr(&binder_type, &constructor, offset_ctor)?;
            }
            for (from, to) in &int_lit_zero_pairs {
                binder_type = self.replace_exact_expr(&binder_type, from, to)?;
            }
            let name = if locals
                .iter()
                .any(|binder| binder.user_name == local.user_name)
            {
                Name::anonymous()
            } else {
                local.user_name.clone()
            };
            let id = FVarId(self.fresh_name()?);
            self.txn
                .lctx
                .add_param(id.clone(), name, binder_type, *binder_info);
            locals.push(
                self.txn
                    .lctx
                    .find(&id)
                    .expect("generalized match binder")
                    .clone(),
            );
            target = self.substitute(body, &Expr::fvar(id))?;
        }
        if state.recursive {
            target = self.recursive_parameters(&mut locals, &mut specializations, target)?;
        }
        // Expose the instantiated motive (beta/zeta/proj/iota), but do not
        // delta-unfold reducible heads (e.g. `@[reducible] def Coprime` or
        // monad aliases) before checking the branch. Ordinary source conversion
        // still unfolds reducible and safe definitions when needed.
        let mut expected =
            self.reduce_source_core(&target, UnificationTransparency::Abbreviations, true)?;
        if fold_nat_offset {
            expected =
                self.fold_nat_offset_expr(&expected, &constructor, nat_offset_pred.as_ref())?;
        }
        if let Some(ref offset_ctor) = offset_ctor {
            expected = self.replace_exact_expr(&expected, &constructor, offset_ctor)?;
        }
        for (from, to) in &int_lit_zero_pairs {
            expected = self.replace_exact_expr(&expected, from, to)?;
        }
        // Fresh generalized parameters shadow their old source names. Clear
        // the old locals only when no retained type or let value needs them;
        // otherwise a captured let would lose its actual free-variable scope.
        // In particular, obsolete dictionaries must not stay searchable merely
        // because their replacement was given the same name.
        // Well-founded calls may retain old identities through cached proof
        // transports. Those ambient locals remain privately available, while
        // ordinary source proof and instance search see the specialized ones.
        if !state.generalized.is_empty()
            && !self.hide_well_founded_match_locals(&state.generalized)?
        {
            self.prune_generalized_match_locals(&state.generalized, &expected)?;
        }
        self.bind_record_matrix_projections(&mut locals)?;
        let binders = BranchBinders {
            unrefined,
            hypotheses,
            locals,
            type_: minor_type.clone(),
            minor: Some(branch.minor),
            source_target: (state.recursive && !state.indices.is_empty())
                .then_some(expected.clone()),
            specializations,
        };
        Ok(match branch.body {
            BranchBody::Syntax(syntax) => MatchStep::Branch {
                syntax,
                expected,
                binders,
            },
            BranchBody::NestedAnonymous {
                rest_name,
                nested,
                generalizing,
            } => {
                let rest = binders
                    .locals
                    .iter()
                    .rev()
                    .find(|local| local.user_name == rest_name)
                    .ok_or_else(|| error(MatchError::InvalidPattern))?;
                let major = Typed {
                    value: Expr::fvar(rest.id.clone()),
                    type_: rest.type_.clone(),
                };
                MatchStep::NestedAnonymous {
                    major,
                    nested,
                    generalizing,
                    expected,
                    binders,
                }
            }
        })
    }

    pub(super) fn accept_match_branch(
        &mut self,
        state: &mut MatchBuild<'_>,
        binders: BranchBinders,
        branch: Typed,
    ) -> Result<(), NatDefinitionElabError> {
        self.resolve_instances(false)?;
        self.flush(false)?;
        let (mut value, obligation) = if let Some(expected) = &binders.source_target {
            let (captured, obligation) =
                self.source_branch_typing_obligation(&branch.value, expected)?;
            (captured.value, Some(obligation))
        } else {
            (self.instantiate(&branch.value)?, None)
        };
        if state.recursive {
            if binders.source_target.is_some() {
                value = self.specialize_locals(&value, &binders.specializations)?;
            }
            value = self.lower_recursive_calls(&value, &binders.hypotheses)?;
        } else {
            value = self.lower_deferred_matrix_calls(&value)?;
        }
        if let Some(obligation) = obligation {
            value = Expr::let_e(
                Name::anonymous(),
                obligation.type_,
                obligation.value,
                value,
                false,
            );
        }
        if value.has_expr_mvar() {
            // The type of a matched numeral may be settled only after the match, and a goal that
            // waits for it, such as the `Decidable (i = 1)` of an arm for `i :: _`, is then solved
            // out here. Move it out of the arm's scope first, as `fun` and `if` do.
            let mut body = Typed {
                value,
                type_: self.instantiate(&branch.type_)?,
            };
            if binders.locals.iter().any(LocalDecl::is_let) {
                self.capture_source_bound_metavars(&binders.locals, &state.saved, &mut body)?;
            } else {
                self.capture_bound_metavars(&binders.locals, &state.saved, &mut body)?;
            }
            value = if self.capture_bound_coercions(&binders.locals, &state.saved, &body)? {
                self.instantiate(&body.value)?
            } else {
                body.value
            };
        }
        for local in binders.locals.into_iter().rev() {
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
        if !binders.unrefined.is_empty() {
            let mut pending: Vec<_> = self.elimination_reads(&value)?.into_iter().collect();
            let mut seen = HashSet::new();
            while let Some(id) = pending.pop() {
                self.tick()?;
                if !seen.insert(id.clone()) {
                    continue;
                }
                if binders.unrefined.contains(&id) {
                    // Finish the other branches first. An actual unresolved
                    // self-reference there must still select the existing
                    // recursive elaboration retry, which rebinds the indices.
                    // A nonrecursive match still refuses before completion.
                    state.unrefined_capture = true;
                    break;
                }
                if let Some(local) = state.saved.find(&id) {
                    pending.extend(self.elimination_reads(&local.type_)?);
                    if let Some(value) = &local.value {
                        pending.extend(self.elimination_reads(value)?);
                    }
                }
            }
        }
        self.txn.lctx = state.saved.clone();
        if state.direct.is_some() {
            state.recursor = Typed {
                value,
                type_: binders.type_,
            };
            return Ok(());
        }
        let minor = binders
            .minor
            .ok_or_else(|| error(MatchError::UnsupportedFamily))?;
        let slot = state
            .completed_minors
            .get_mut(minor)
            .ok_or_else(|| error(MatchError::UnsupportedFamily))?;
        if slot.is_some() {
            return Err(error(MatchError::DuplicateConstructor));
        }
        *slot = Some(Typed {
            value,
            type_: binders.type_,
        });
        Ok(())
    }

    /// Fold canonical `@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) <lhs> k`
    /// where `<lhs> == target_lhs`:
    /// - When `pred = Some(p)` (`Nat.succ p` offset branch): `(Nat.succ p) + k` → `p + (k + 1)`
    ///   (so multi-step offset patterns `b + 2`, `b + 3` match Lean 4's `b + 2` instead of `(b + 1) + 1`).
    /// - When `pred = None` (`Nat.zero` literal branch): `Nat.zero + k` → `k`
    ///   (so `| .ofNat 1` gets `1` instead of `0 + 1`).
    ///
    /// Both transformations are kernel-definitional in Lean 4 since `Nat.add` recurses on its
    /// second argument.
    pub(in crate::source) fn fold_nat_offset_expr(
        &mut self,
        root: &Expr,
        target_lhs: &Expr,
        pred: Option<&Expr>,
    ) -> Result<Expr, NatDefinitionElabError> {
        let mut done: HashMap<usize, Expr> = HashMap::new();
        let mut retained = Vec::new();
        let mut work = vec![(root.clone(), false)];
        while let Some((term, exit)) = work.pop() {
            self.tick()?;
            let key = term.allocation_identity();
            if done.contains_key(&key) {
                continue;
            }
            if !exit {
                if let Some((rhs_expr, k)) = match_canonical_nat_add_lit(&term, target_lhs) {
                    let replacement = match pred {
                        Some(p) => k
                            .checked_add(1)
                            .and_then(|next_k| self.nat_add_lit_expr(p, next_k)),
                        None => Some(rhs_expr),
                    };
                    if let Some(rebuilt) = replacement {
                        done.insert(key, rebuilt);
                        retained.push(term);
                        continue;
                    }
                }
                work.push((term.clone(), true));
                match term.node() {
                    ExprNode::App { f, a } => {
                        work.push((a.clone(), false));
                        work.push((f.clone(), false));
                    }
                    ExprNode::Lam {
                        binder_type, body, ..
                    }
                    | ExprNode::ForallE {
                        binder_type, body, ..
                    } => {
                        work.push((body.clone(), false));
                        work.push((binder_type.clone(), false));
                    }
                    ExprNode::LetE {
                        type_, value, body, ..
                    } => {
                        work.push((body.clone(), false));
                        work.push((value.clone(), false));
                        work.push((type_.clone(), false));
                    }
                    ExprNode::Proj { expr, .. } | ExprNode::MData { expr, .. } => {
                        work.push((expr.clone(), false));
                    }
                    _ => {}
                }
                continue;
            }
            let rebuilt = match term.node() {
                ExprNode::App { f, a } => {
                    let nf = done[&f.allocation_identity()].clone();
                    let na = done[&a.allocation_identity()].clone();
                    if nf.allocation_identity() == f.allocation_identity()
                        && na.allocation_identity() == a.allocation_identity()
                    {
                        term.clone()
                    } else {
                        Expr::app(nf, na)
                    }
                }
                ExprNode::Lam {
                    binder_name,
                    binder_type,
                    body,
                    binder_info,
                } => {
                    let nt = done[&binder_type.allocation_identity()].clone();
                    let nb = done[&body.allocation_identity()].clone();
                    if nt.allocation_identity() == binder_type.allocation_identity()
                        && nb.allocation_identity() == body.allocation_identity()
                    {
                        term.clone()
                    } else {
                        Expr::lam(binder_name.clone(), nt, nb, *binder_info)
                    }
                }
                ExprNode::ForallE {
                    binder_name,
                    binder_type,
                    body,
                    binder_info,
                } => {
                    let nt = done[&binder_type.allocation_identity()].clone();
                    let nb = done[&body.allocation_identity()].clone();
                    if nt.allocation_identity() == binder_type.allocation_identity()
                        && nb.allocation_identity() == body.allocation_identity()
                    {
                        term.clone()
                    } else {
                        Expr::forall_e(binder_name.clone(), nt, nb, *binder_info)
                    }
                }
                ExprNode::LetE {
                    decl_name,
                    type_,
                    value,
                    body,
                    non_dep,
                } => {
                    let nt = done[&type_.allocation_identity()].clone();
                    let nv = done[&value.allocation_identity()].clone();
                    let nb = done[&body.allocation_identity()].clone();
                    if nt.allocation_identity() == type_.allocation_identity()
                        && nv.allocation_identity() == value.allocation_identity()
                        && nb.allocation_identity() == body.allocation_identity()
                    {
                        term.clone()
                    } else {
                        Expr::let_e(decl_name.clone(), nt, nv, nb, *non_dep)
                    }
                }
                ExprNode::Proj {
                    struct_name,
                    idx,
                    expr,
                } => {
                    let ne = done[&expr.allocation_identity()].clone();
                    if ne.allocation_identity() == expr.allocation_identity() {
                        term.clone()
                    } else {
                        Expr::proj(struct_name.clone(), *idx, ne)
                    }
                }
                ExprNode::MData { data, expr } => {
                    let ne = done[&expr.allocation_identity()].clone();
                    if ne.allocation_identity() == expr.allocation_identity() {
                        term.clone()
                    } else {
                        Expr::mdata(data.clone(), ne)
                    }
                }
                _ => term.clone(),
            };
            done.insert(key, rebuilt);
            retained.push(term);
        }
        Ok(done
            .remove(&root.allocation_identity())
            .expect("folded root"))
    }

    pub(in crate::source) fn replace_exact_expr(
        &mut self,
        root: &Expr,
        from: &Expr,
        to: &Expr,
    ) -> Result<Expr, NatDefinitionElabError> {
        let mut done: HashMap<usize, Expr> = HashMap::new();
        let mut retained = Vec::new();
        let mut work = vec![(root.clone(), false)];
        while let Some((term, exit)) = work.pop() {
            self.tick()?;
            let key = term.allocation_identity();
            if done.contains_key(&key) {
                continue;
            }
            if &term == from {
                done.insert(key, to.clone());
                retained.push(term);
                continue;
            }
            if !exit {
                work.push((term.clone(), true));
                match term.node() {
                    ExprNode::App { f, a } => {
                        work.push((a.clone(), false));
                        work.push((f.clone(), false));
                    }
                    ExprNode::Lam {
                        binder_type, body, ..
                    }
                    | ExprNode::ForallE {
                        binder_type, body, ..
                    } => {
                        work.push((body.clone(), false));
                        work.push((binder_type.clone(), false));
                    }
                    ExprNode::LetE {
                        type_, value, body, ..
                    } => {
                        work.push((body.clone(), false));
                        work.push((value.clone(), false));
                        work.push((type_.clone(), false));
                    }
                    ExprNode::Proj { expr, .. } | ExprNode::MData { expr, .. } => {
                        work.push((expr.clone(), false));
                    }
                    _ => {}
                }
                continue;
            }
            let child = |expr: &Expr| done[&expr.allocation_identity()].clone();
            let rebuilt = match term.node() {
                ExprNode::App { f, a } => {
                    let nf = child(f);
                    let na = child(a);
                    if nf.allocation_identity() == f.allocation_identity()
                        && na.allocation_identity() == a.allocation_identity()
                    {
                        term.clone()
                    } else {
                        Expr::app(nf, na)
                    }
                }
                ExprNode::Lam {
                    binder_name,
                    binder_type,
                    body,
                    binder_info,
                } => {
                    let nt = child(binder_type);
                    let nb = child(body);
                    if nt.allocation_identity() == binder_type.allocation_identity()
                        && nb.allocation_identity() == body.allocation_identity()
                    {
                        term.clone()
                    } else {
                        Expr::lam(binder_name.clone(), nt, nb, *binder_info)
                    }
                }
                ExprNode::ForallE {
                    binder_name,
                    binder_type,
                    body,
                    binder_info,
                } => {
                    let nt = child(binder_type);
                    let nb = child(body);
                    if nt.allocation_identity() == binder_type.allocation_identity()
                        && nb.allocation_identity() == body.allocation_identity()
                    {
                        term.clone()
                    } else {
                        Expr::forall_e(binder_name.clone(), nt, nb, *binder_info)
                    }
                }
                ExprNode::LetE {
                    decl_name,
                    type_,
                    value,
                    body,
                    non_dep,
                } => {
                    let nt = child(type_);
                    let nv = child(value);
                    let nb = child(body);
                    if nt.allocation_identity() == type_.allocation_identity()
                        && nv.allocation_identity() == value.allocation_identity()
                        && nb.allocation_identity() == body.allocation_identity()
                    {
                        term.clone()
                    } else {
                        Expr::let_e(decl_name.clone(), nt, nv, nb, *non_dep)
                    }
                }
                ExprNode::Proj {
                    struct_name,
                    idx,
                    expr,
                } => {
                    let ne = child(expr);
                    if ne.allocation_identity() == expr.allocation_identity() {
                        term.clone()
                    } else {
                        Expr::proj(struct_name.clone(), *idx, ne)
                    }
                }
                ExprNode::MData { data, expr } => {
                    let ne = child(expr);
                    if ne.allocation_identity() == expr.allocation_identity() {
                        term.clone()
                    } else {
                        Expr::mdata(data.clone(), ne)
                    }
                }
                _ => term.clone(),
            };
            done.insert(key, rebuilt);
            retained.push(term);
        }
        Ok(done[&root.allocation_identity()].clone())
    }
}

pub(super) fn single_explicit_field_head(
    info: &fln_env::constants::ConstructorVal,
) -> Option<&Name> {
    let mut type_ = &info.base.type_;
    for index in 0..(info.num_params as usize + info.num_fields as usize) {
        let ExprNode::ForallE {
            binder_type,
            body,
            binder_info,
            ..
        } = type_.node()
        else {
            return None;
        };
        if index >= info.num_params as usize && matches!(binder_info, BinderInfo::Default) {
            let mut head = binder_type;
            while let ExprNode::App { f, .. } = head.node() {
                head = f;
            }
            return match head.node() {
                ExprNode::Const { name, .. } => Some(name),
                _ => None,
            };
        }
        type_ = body;
    }
    None
}

/// Recognize exact canonical `@HAdd.hAdd.{0,0,0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) lhs (@OfNat.ofNat.{0} Nat k (instOfNatNat k))`
/// where `lhs == target_lhs`, returning `(rhs_expr, k)`.
fn match_canonical_nat_add_lit(expr: &Expr, target_lhs: &Expr) -> Option<(Expr, u64)> {
    let (head, args) = operators::spine(expr);
    let ExprNode::Const { name, levels } = head.node() else {
        return None;
    };
    if *name != Name::from_components(["HAdd", "hAdd"])
        || levels.len() != 3
        || !levels.iter().all(Level::is_zero)
        || args.len() != 6
    {
        return None;
    }
    let is_nat = |e: &Expr| {
        matches!(
            e.node(),
            ExprNode::Const { name, levels }
                if *name == Name::from_components(["Nat"]) && levels.is_empty()
        )
    };
    if !is_nat(&args[0]) || !is_nat(&args[1]) || !is_nat(&args[2]) || args[4] != *target_lhs {
        return None;
    }
    let (inst_head, inst_args) = operators::spine(&args[3]);
    if !matches!(
        inst_head.node(),
        ExprNode::Const { name, levels }
            if *name == Name::from_components(["instHAdd"])
                && levels.len() == 1
                && levels[0].is_zero()
    ) || inst_args.len() != 2
        || !is_nat(&inst_args[0])
        || !matches!(
            inst_args[1].node(),
            ExprNode::Const { name, levels }
                if *name == Name::from_components(["instAddNat"]) && levels.is_empty()
        )
    {
        return None;
    }
    let (rhs_head, rhs_args) = operators::spine(&args[5]);
    if !matches!(
        rhs_head.node(),
        ExprNode::Const { name, levels }
            if *name == Name::from_components(["OfNat", "ofNat"])
                && levels.len() == 1
                && levels[0].is_zero()
    ) || rhs_args.len() != 3
        || !is_nat(&rhs_args[0])
    {
        return None;
    }
    let ExprNode::Lit {
        literal: fln_core::expr::Literal::Nat(lit),
    } = rhs_args[1].node()
    else {
        return None;
    };
    let k = lit.to_u64()?;
    let (of_nat_inst_head, of_nat_inst_args) = operators::spine(&rhs_args[2]);
    if !matches!(
        of_nat_inst_head.node(),
        ExprNode::Const { name, levels }
            if *name == Name::from_components(["instOfNatNat"]) && levels.is_empty()
    ) || of_nat_inst_args.len() != 1
        || of_nat_inst_args[0] != rhs_args[1]
    {
        return None;
    }
    Some((args[5].clone(), k))
}
