//! Constructor-derived checking of data and propositional inductive families.
//!
//! Every expected minor and iota rule is rebuilt from the family and constructor
//! telescopes, never copied from the recursor being checked. Recursive fields
//! must use the original parameters and universes; indices may change. Their
//! actual index expressions determine every induction hypothesis and recursive
//! call. Strictly positive function-valued children retain their argument telescopes,
//! including binders and recursive applications exposed by no-delta reduction.
//! Single and mutual family signatures whose written type does not reach its
//! sort are read through weak head normalization in the predecessor environment.
//! Nested translation still requires an exposed original family telescope.
//! Nested occurrences under unrelated type constructors remain unsupported.
mod mutual;
mod nested;
pub(super) use mutual::admit as admit_mutual;
pub(super) use nested::admit as admit_nested;

use super::*;
use crate::infer::LocalDeclaration;
use crate::term::{
    TermBudget, TermOutcome, copy_compact_subterm_with, raise_external_bounds_with,
    substitute_bound_with,
};
use crate::whnf::{WhnfContext, whnf_at_with, whnf_core_at_with};
use std::collections::BTreeMap;

/// A family's telescope as the pin reads it. `check_inductive_types` takes the
/// weak head normal form of the declared type before it tests for each binder
/// and before `ensure_sort` (vendored `inductive.cpp:222`, `:240`, `:245`),
/// and `mk_rec_infos` reads the motive's index binders through the same
/// reductions (`:596`, `:606`). A definition can therefore supply indices and
/// the result sort: Mathlib's `FiniteInter.finiteInterClosure : Set (Set α)`
/// has one index, exposed by unfolding `Set α := α → Prop`, and
/// `ObjectProperty.ofObj : ObjectProperty C` one, by unfolding
/// `ObjectProperty C := C → Prop`.
enum Telescope {
    /// `Π binders, Sort l`, rebuilt from the reduced binders with exactly the
    /// claimed number of binders. Each domain is the reduced binder's own,
    /// as the pin's locals are (`mk_local_decl_for`).
    Exposed(WireExpr),
    /// Reduction completed and reached a sort after a different number of
    /// binders than the metadata claims.
    Miscounted,
    /// Reduction completed at a head that is neither a binder nor a sort.
    Stuck,
    /// The independent reducer refused an unsupported operation.
    Unreduced,
}

#[derive(Clone)]
struct Binder {
    name: WireName,
    style: BinderStyle,
    domain: WireExpr,
}
struct RecursiveField {
    field: usize,
    arguments: Vec<Binder>,
    indices: Vec<WireExpr>,
}
struct Constructor<'a> {
    entry: &'a ConstantEntry,
    fields: Vec<Binder>,
    /// Each index expression is scoped over parameters and fields BEFORE this
    /// recursive field, not the complete constructor telescope.
    recursive: Vec<RecursiveField>,
    result_indices: Vec<WireExpr>,
}
struct Shape<'a> {
    name: &'a WireName,
    levels: &'a [WireName],
    parameters: Vec<Binder>,
    indices: Vec<Binder>,
    constructors: Vec<Constructor<'a>>,
    motive_universe: Option<&'a WireName>,
}
struct Audit<'a> {
    // The block's declared safety controls only positivity and the inference
    // quarantine. Every constructor/recursor must carry this same safety.
    safety: ConstantSafety,
    budget: AdmissionBudget,
    comparison: &'a mut StructuralComparisonControl,
    cancelled: &'a mut dyn FnMut() -> bool,
}

fn overflow() -> InductiveVerdict {
    InductiveVerdict::InternalFault(InductiveFault::ExpectedArenaOverflow)
}
fn arena_limit(observed: usize) -> InductiveVerdict {
    InductiveVerdict::Deferred(InductiveSupportLimit::ExpectedArenaUnits {
        observed,
        limit: MAX_INDUCTIVE_EXPECTED_ARENA_UNITS,
    })
}
fn constructor_error(name: &WireName) -> InductiveVerdict {
    InductiveVerdict::Rejected(InductiveRejection::ConstructorShape { name: name.clone() })
}
fn recursor_error(name: &WireName) -> InductiveVerdict {
    InductiveVerdict::Rejected(InductiveRejection::RecursorShape { name: name.clone() })
}
fn size(term: &WireExpr) -> usize {
    term.nodes().len().saturating_add(term.levels().len())
}

fn positive_normal(normal: &crate::universe::NormalizedLevel) -> bool {
    let mut positive = Vec::with_capacity(normal.nodes().len());
    for node in normal.nodes() {
        let yes = match node {
            NormalNode::Succ(_) => true,
            NormalNode::Max(a, b) => positive[a.index()] || positive[b.index()],
            NormalNode::IMax(_, b) => positive[b.index()],
            NormalNode::Zero | NormalNode::Parameter(_) | NormalNode::Meta(_) => false,
        };
        positive.push(yes);
    }
    positive[normal.root().index()]
}

/// Whether `term` reaches a normalizable sort after `count` binders, including
/// universe-polymorphic sorts (`Sort u`, `Sort (imax u v)`) whose elimination
/// policy is decided below by `positive_normal` (`elim_only_at_universe_zero`).
pub(super) fn sort_result(term: &WireExpr, count: u32) -> bool {
    if count as usize > MAX_NONRECURSIVE_FIELDS || size(term) > MAX_INDUCTIVE_EXPECTED_ARENA_UNITS {
        return false;
    }
    let Some((_, tail)) = peel_binders_at(term, term.root(), count as usize) else {
        return false;
    };
    let Some(ExprNode::Sort { level }) = term.node(tail) else {
        return false;
    };
    normalize(&WireLevel::from_parts(term.levels().to_vec(), *level)).is_ok()
}

/// The generic predicate route is selected only at a definitely zero sort.
/// Sort u, whose proposition/data status can vary, keeps its existing routes.
pub(super) fn proposition_result(term: &WireExpr, count: u32) -> bool {
    if count as usize > MAX_NONRECURSIVE_FIELDS || size(term) > MAX_INDUCTIVE_EXPECTED_ARENA_UNITS {
        return false;
    }
    let Some((_, tail)) = peel_binders_at(term, term.root(), count as usize) else {
        return false;
    };
    let Some(ExprNode::Sort { level }) = term.node(tail) else {
        return false;
    };
    normalize(&WireLevel::from_parts(term.levels().to_vec(), *level))
        .ok()
        .and_then(|n| explicit_normal_universe(&n))
        == Some(0)
}

impl Audit<'_> {
    fn checking_safety(&self) -> DefinitionSafety {
        match self.safety {
            ConstantSafety::Safe => DefinitionSafety::Safe,
            ConstantSafety::Unsafe => DefinitionSafety::Unsafe,
        }
    }

    /// KR-607 inspects the written fields, not their reduced types or generated
    /// induction hypotheses (`inductive.cpp:264-310`). A head redex can expose
    /// function binders without making the written field reflexive. In unsafe
    /// blocks a negative/nonuniform field can mention a family without being
    /// a recursive argument of its recursor (KR-605/801).
    fn occurrence_flags(
        &mut self,
        fields: &[Binder],
        names: &[WireName],
    ) -> Result<(bool, bool), InductiveVerdict> {
        let mut recursive = false;
        let mut reflexive = false;
        for field in fields {
            self.tick()?;
            let probe = ConstructorField {
                source: &field.domain,
                name: &field.name,
                style: field.style,
                type_root: field.domain.root(),
            };
            for name in names {
                if field_mentions_inductive(&probe, name, self.comparison, self.cancelled)? {
                    recursive = true;
                    reflexive |= matches!(
                        field.domain.node(field.domain.root()),
                        Some(ExprNode::Forall { .. })
                    );
                    break;
                }
            }
        }
        Ok((recursive, reflexive))
    }
    fn tick(&mut self) -> Result<(), InductiveVerdict> {
        self.comparison
            .comparison(self.cancelled)
            .map_err(|stop| InductiveVerdict::Inconclusive(InductiveStop::Structural(stop)))
    }
    fn term_budget(&self) -> TermBudget {
        let budget = self.budget.inference.materialization;
        TermBudget {
            max_arena_nodes: budget
                .max_arena_nodes
                .min(MAX_INDUCTIVE_EXPECTED_ARENA_UNITS as u64),
            max_output_units: budget
                .max_output_units
                .min(MAX_INDUCTIVE_EXPECTED_ARENA_UNITS as u64),
            ..budget
        }
    }
    fn term(result: TermOutcome<WireExpr>) -> Result<WireExpr, InductiveVerdict> {
        match result {
            TermOutcome::Complete(term) => Ok(term),
            TermOutcome::Inconclusive(stop) => {
                Err(InductiveVerdict::Inconclusive(InductiveStop::Term(stop)))
            }
            TermOutcome::InternalFault(fault) => {
                Err(InductiveVerdict::InternalFault(InductiveFault::Term(fault)))
            }
        }
    }
    fn piece(&mut self, source: &WireExpr, root: ExprId) -> Result<WireExpr, InductiveVerdict> {
        self.tick()?;
        Self::term(copy_compact_subterm_with(
            source,
            root,
            self.term_budget(),
            self.cancelled,
        ))
    }
    fn equal(&mut self, actual: &WireExpr, expected: &WireExpr) -> Result<bool, InductiveVerdict> {
        compare_inductive_expression(actual, expected, self.comparison, self.cancelled)
    }
    fn peel(
        &mut self,
        source: &WireExpr,
        count: usize,
    ) -> Result<(Vec<Binder>, WireExpr), InductiveVerdict> {
        let mut tail = source.root();
        let mut binders = Vec::with_capacity(count);
        for _ in 0..count {
            self.tick()?;
            let Some(ExprNode::Forall {
                binder_name,
                binder_type,
                body,
                style,
            }) = source.node(tail)
            else {
                return Err(InductiveVerdict::Deferred(
                    InductiveSupportLimit::ResultUniverse,
                ));
            };
            binders.push(Binder {
                name: binder_name.clone(),
                style: *style,
                domain: self.piece(source, *binder_type)?,
            });
            tail = *body;
        }
        Ok((binders, self.piece(source, tail)?))
    }
    /// Recursor locals consume only outer, exactly applied type annotations.
    /// Work entirely in the independent wire arena; never trust a recursor's
    /// own domains or call the primary kernel's normalizer to derive them.
    fn recursor_binders(&mut self, binders: &mut [Binder]) -> Result<(), InductiveVerdict> {
        for binder in binders {
            let source = &binder.domain;
            let mut root = source.root();
            'annotations: loop {
                self.tick()?;
                let mut head = root;
                let mut arguments = Vec::with_capacity(2);
                while let Some(ExprNode::Apply { function, argument }) = source.node(head) {
                    self.tick()?;
                    if arguments.len() == 2 {
                        break 'annotations;
                    }
                    arguments.push(*argument);
                    head = *function;
                }
                let Some(ExprNode::Constant { name, .. }) = source.node(head) else {
                    break;
                };
                let [crate::wire::NamePart::Text(name)] = name.parts() else {
                    break;
                };
                let arity = match name.as_str() {
                    "outParam" | "semiOutParam" => 1,
                    "optParam" | "autoParam" => 2,
                    _ => break,
                };
                if arguments.len() != arity {
                    break;
                }
                // Reverse application order: the retained TYPE is the first
                // argument, never the optParam default or autoParam tactic.
                root = arguments[arity - 1];
            }
            if root != source.root() {
                binder.domain = self.piece(source, root)?;
            }
        }
        Ok(())
    }
    fn import(
        &mut self,
        builder: &mut StructuralTermBuilder,
        term: &WireExpr,
    ) -> Result<ExprId, InductiveVerdict> {
        self.tick()?;
        let units = builder
            .nodes
            .len()
            .saturating_add(builder.levels.len())
            .saturating_add(size(term));
        if units > MAX_INDUCTIVE_EXPECTED_ARENA_UNITS {
            return Err(arena_limit(units));
        }
        builder.import(term, term.root()).ok_or_else(overflow)
    }
    fn shifted(
        &mut self,
        builder: &mut StructuralTermBuilder,
        term: &WireExpr,
        amount: usize,
        cutoff: usize,
    ) -> Result<ExprId, InductiveVerdict> {
        self.tick()?;
        let term = Self::term(raise_external_bounds_with(
            term,
            amount as u32,
            cutoff as u32,
            self.term_budget(),
            &mut *self.cancelled,
        ))?;
        self.import(builder, &term)
    }
    /// Insert recursor binders between parameters and a constructor's fields,
    /// then append the later fields/hypotheses. Separate cutoffs preserve
    /// dependencies within the original constructor telescope.
    fn relocated(
        &mut self,
        builder: &mut StructuralTermBuilder,
        term: &WireExpr,
        fields: usize,
        recursor_binders: usize,
        later: usize,
    ) -> Result<ExprId, InductiveVerdict> {
        self.tick()?;
        let term = Self::term(raise_external_bounds_with(
            term,
            recursor_binders as u32,
            fields as u32,
            self.term_budget(),
            &mut *self.cancelled,
        ))?;
        self.shifted(builder, &term, later, 0)
    }
    /// Relocate the ambient telescope without moving the function's own
    /// arguments. Both shifts keep those innermost bounds fixed.
    fn relocated_under(
        &mut self,
        builder: &mut StructuralTermBuilder,
        term: &WireExpr,
        fields: usize,
        recursor_binders: usize,
        later: usize,
        inner: usize,
    ) -> Result<ExprId, InductiveVerdict> {
        self.tick()?;
        let term = Self::term(raise_external_bounds_with(
            term,
            recursor_binders as u32,
            (fields + inner) as u32,
            self.term_budget(),
            &mut *self.cancelled,
        ))?;
        self.shifted(builder, &term, later, inner)
    }

    fn recursive_field(
        &mut self,
        term: &WireExpr,
        name: &WireName,
        levels: &[WireName],
        parameters: usize,
        field: usize,
        indices: usize,
    ) -> Result<Option<RecursiveField>, InductiveVerdict> {
        let mut tail = term.root();
        let mut count = 0usize;
        loop {
            self.tick()?;
            match term.node(tail) {
                Some(ExprNode::Metadata { expression, .. }) => tail = *expression,
                Some(ExprNode::Forall {
                    binder_type, body, ..
                }) => {
                    // Strict positivity forbids the family in *any* function
                    // domain, even if the final codomain is a valid occurrence.
                    let probe = ConstructorField {
                        source: term,
                        name,
                        style: BinderStyle::Default,
                        type_root: *binder_type,
                    };
                    if self.safety == ConstantSafety::Safe
                        && field_mentions_inductive(&probe, name, self.comparison, self.cancelled)?
                    {
                        return Err(constructor_error(name));
                    }
                    count = count.saturating_add(1);
                    if count > MAX_NONRECURSIVE_FIELDS {
                        return Err(InductiveVerdict::Deferred(
                            InductiveSupportLimit::FieldCount {
                                observed: count,
                                limit: MAX_NONRECURSIVE_FIELDS,
                            },
                        ));
                    }
                    tail = *body;
                }
                _ => break,
            }
        }
        let result = self.piece(term, tail)?;
        let Some(indices) =
            self.family_indices(&result, name, levels, parameters, field + count, indices)?
        else {
            return Ok(None);
        };
        // Rebuild each argument domain at its own lexical depth. Metadata on
        // telescope nodes is transparent, but no binder is silently skipped.
        let mut arguments = Vec::with_capacity(count);
        let mut cursor = term.root();
        while arguments.len() < count {
            self.tick()?;
            match term.node(cursor) {
                Some(ExprNode::Metadata { expression, .. }) => cursor = *expression,
                Some(ExprNode::Forall {
                    binder_name,
                    binder_type,
                    body,
                    style,
                }) => {
                    arguments.push(Binder {
                        name: binder_name.clone(),
                        style: *style,
                        domain: self.piece(term, *binder_type)?,
                    });
                    cursor = *body;
                }
                _ => return Err(constructor_error(name)),
            }
        }
        Ok(Some(RecursiveField {
            field,
            arguments,
            indices,
        }))
    }

    #[allow(clippy::too_many_arguments)]
    fn family_indices(
        &mut self,
        term: &WireExpr,
        name: &WireName,
        levels: &[WireName],
        parameters: usize,
        fields: usize,
        indices: usize,
    ) -> Result<Option<Vec<WireExpr>>, InductiveVerdict> {
        let mut root = term.root();
        let mut arguments = Vec::with_capacity(indices);
        for _ in 0..indices {
            self.tick()?;
            while let Some(ExprNode::Metadata { expression, .. }) = term.node(root) {
                self.tick()?;
                root = *expression;
            }
            let Some(ExprNode::Apply { function, argument }) = term.node(root) else {
                return Ok(None);
            };
            arguments.push(self.piece(term, *argument)?);
            root = *function;
        }
        let mut builder = StructuralTermBuilder::new();
        let expected = application(&mut builder, name, levels, parameters, fields);
        let expected = self.finish(builder, expected)?;
        let prefix = self.piece(term, root)?;
        if !self.equal(&prefix, &expected)? {
            return Ok(None);
        }
        for argument in &arguments {
            let probe = ConstructorField {
                source: argument,
                name,
                style: BinderStyle::Default,
                type_root: argument.root(),
            };
            if field_mentions_inductive(&probe, name, self.comparison, self.cancelled)? {
                return Ok(None);
            }
        }
        arguments.reverse();
        Ok(Some(arguments))
    }
    fn open(
        &mut self,
        term: &WireExpr,
        locals: &[LocalDeclaration],
    ) -> Result<WireExpr, InductiveVerdict> {
        let mut term = term.clone();
        for local in locals.iter().rev() {
            self.tick()?;
            let mut builder = StructuralTermBuilder::new();
            let root = builder.expression(ExprNode::Free {
                name: local.name().clone(),
            });
            let value = builder.finish(root).ok_or_else(overflow)?;
            term = Self::term(substitute_bound_with(
                &term,
                0,
                &value,
                self.term_budget(),
                &mut *self.cancelled,
            ))?;
        }
        Ok(term)
    }
    /// Whether parameter `parameter` of `constructor` has the family's domain.
    /// The pin converts the two (`is_def_eq`, vendored `inductive.cpp:430`),
    /// with the earlier parameters instantiated as the family's locals:
    /// Mathlib's `Cat.FreeReflRel` binds its third parameter, an index Lean
    /// promoted, as `X : V` in `mk` and as `X : Paths V` in the family, equal
    /// only by unfolding `Paths V := V`. The domains as written are compared
    /// first. When they differ the conversion runs as KR-974's does: untyped,
    /// then the typed lane for a pair that defers. Only a completed mismatch
    /// rejects; a deferral, stop, refusal or fault keeps its own outcome.
    #[allow(clippy::too_many_arguments)]
    fn parameter_domain_converts(
        &mut self,
        environment: &ConstantEnvironment,
        locals: &[LocalDeclaration],
        levels: &[WireName],
        constructor: &WireName,
        parameter: usize,
        actual: &WireExpr,
        expected: &WireExpr,
    ) -> Result<bool, InductiveVerdict> {
        if self.equal(actual, expected)? {
            return Ok(true);
        }
        let actual = self.open(actual, locals)?;
        let expected = self.open(expected, locals)?;
        let context = InferenceContext::new(locals.to_vec(), levels.to_vec(), environment.clone())
            .map_err(|_| overflow())?
            .admitting(self.checking_safety());
        let deferred = || {
            InductiveVerdict::Deferred(InductiveSupportLimit::ParameterConversion {
                constructor: constructor.clone(),
                parameter,
            })
        };
        match def_eq_before_typed_with(
            &actual,
            &expected,
            context.reduction(),
            self.budget.conversion,
            &mut *self.cancelled,
        ) {
            DefEqOutcome::Equal(_) => Ok(true),
            DefEqOutcome::NotEqual { .. } => Ok(false),
            DefEqOutcome::Refused { side, refusal, .. } => Err(InductiveVerdict::Rejected(
                InductiveRejection::ParameterConversionRefused {
                    constructor: constructor.clone(),
                    parameter,
                    side,
                    refusal: Box::new(refusal),
                },
            )),
            DefEqOutcome::Inconclusive(stop) => {
                if stop.missing_theorem_body().is_some() {
                    let mut budget = self.budget.inference;
                    budget.defeq = self.budget.conversion;
                    match crate::infer::proof_conversion_with(
                        &actual,
                        &expected,
                        &context,
                        InferenceMode::Checking {
                            declaration_safety: self.checking_safety(),
                        },
                        budget,
                        &mut *self.cancelled,
                    ) {
                        crate::infer::ProofConversionOutcome::Complete { equal: true, .. } => {
                            return Ok(true);
                        }
                        crate::infer::ProofConversionOutcome::Halted(outcome) => match *outcome {
                            InferenceOutcome::Inconclusive(stop) => {
                                return Err(InductiveVerdict::Inconclusive(
                                    InductiveStop::ParameterProofConversion {
                                        constructor: constructor.clone(),
                                        parameter,
                                        stop: Box::new(stop),
                                    },
                                ));
                            }
                            InferenceOutcome::InternalFault { fault, .. } => {
                                return Err(InductiveVerdict::InternalFault(
                                    InductiveFault::ParameterProofConversion {
                                        constructor: constructor.clone(),
                                        parameter,
                                        fault: Box::new(fault),
                                    },
                                ));
                            }
                            _ => {}
                        },
                        _ => {}
                    }
                }
                Err(InductiveVerdict::Inconclusive(
                    InductiveStop::ParameterConversion {
                        constructor: constructor.clone(),
                        parameter,
                        stop: Box::new(stop),
                    },
                ))
            }
            DefEqOutcome::InternalFault(fault) => Err(InductiveVerdict::InternalFault(
                InductiveFault::ParameterConversion {
                    constructor: constructor.clone(),
                    parameter,
                    fault: Box::new(fault),
                },
            )),
            DefEqOutcome::Deferred { .. } => {
                let mut budget = self.budget.inference;
                budget.defeq = self.budget.conversion;
                match crate::infer::proof_conversion_with(
                    &actual,
                    &expected,
                    &context,
                    InferenceMode::Checking {
                        declaration_safety: self.checking_safety(),
                    },
                    budget,
                    &mut *self.cancelled,
                ) {
                    crate::infer::ProofConversionOutcome::Complete { equal: true, .. } => Ok(true),
                    crate::infer::ProofConversionOutcome::Complete { equal: false, .. } => {
                        Err(deferred())
                    }
                    crate::infer::ProofConversionOutcome::Halted(outcome) => match *outcome {
                        InferenceOutcome::Inconclusive(stop) => {
                            Err(InductiveVerdict::Inconclusive(
                                InductiveStop::ParameterProofConversion {
                                    constructor: constructor.clone(),
                                    parameter,
                                    stop: Box::new(stop),
                                },
                            ))
                        }
                        InferenceOutcome::InternalFault { fault, .. } => {
                            Err(InductiveVerdict::InternalFault(
                                InductiveFault::ParameterProofConversion {
                                    constructor: constructor.clone(),
                                    parameter,
                                    fault: Box::new(fault),
                                },
                            ))
                        }
                        _ => Err(deferred()),
                    },
                }
            }
        }
    }
    fn append_local(
        &mut self,
        locals: &mut Vec<LocalDeclaration>,
        domain: &WireExpr,
    ) -> Result<WireExpr, InductiveVerdict> {
        let open = self.open(domain, locals)?;
        let name = checker_child(
            &checker_atom("_fln_uniform_parameter"),
            &locals.len().to_string(),
        );
        locals.push(LocalDeclaration::assumption(name, open.clone()));
        Ok(open)
    }
    fn finish(
        &mut self,
        builder: StructuralTermBuilder,
        root: ExprId,
    ) -> Result<WireExpr, InductiveVerdict> {
        self.tick()?;
        let units = builder.nodes.len().saturating_add(builder.levels.len());
        if units > MAX_INDUCTIVE_EXPECTED_ARENA_UNITS {
            return Err(arena_limit(units));
        }
        builder.finish(root).ok_or_else(overflow)
    }

    /// Use the written telescope when it already exposes the claimed binders
    /// and result sort; otherwise read it through WHNF as the pin does. The
    /// caller must still check the ORIGINAL declaration in this predecessor
    /// environment before staging the family or any of its siblings.
    fn family_telescope(
        &mut self,
        environment: &ConstantEnvironment,
        inductive: &ConstantEntry,
        count: usize,
    ) -> Result<WireExpr, InductiveVerdict> {
        let declaration = inductive.declaration();
        let type_ = declaration.type_();
        let written = peel_binders_at(type_, type_.root(), count);
        match written {
            Some((_, tail)) if is_sort_at(type_, tail) => Ok(type_.clone()),
            _ => match self.reduced_telescope(environment, declaration, count)? {
                Telescope::Exposed(reduced) => Ok(reduced),
                // A completed reduction can establish that the claimed binder
                // count is wrong. An unavailable reduction cannot reject it.
                Telescope::Miscounted => Err(constructor_error(inductive.name())),
                Telescope::Stuck if written.is_none() => Err(constructor_error(inductive.name())),
                Telescope::Stuck | Telescope::Unreduced => Err(InductiveVerdict::Deferred(
                    InductiveSupportLimit::ResultUniverse,
                )),
            },
        }
    }

    /// Read `declaration`'s telescope through weak head normalization, as the
    /// pin does (see [`Telescope`]): reduce the remaining type, take a binder
    /// while one is exposed, and stop at a sort. The reduction runs on the
    /// checker's own reducer in the declaration's checking scope, so delta
    /// unfolds exactly the definitions the declaration may reference. The
    /// remaining type keeps the earlier binders as loose bound variables, so
    /// every reduced domain is already scoped over its predecessors and the
    /// rebuilt telescope needs no re-abstraction.
    fn reduced_telescope(
        &mut self,
        environment: &ConstantEnvironment,
        declaration: &ConstantDeclaration,
        count: usize,
    ) -> Result<Telescope, InductiveVerdict> {
        let context = WhnfContext::new(Vec::new(), Vec::new(), environment.clone())
            .admitting(checking_scope(declaration));
        let mut binders: Vec<Binder> = Vec::with_capacity(count);
        let mut remaining = declaration.type_().clone();
        loop {
            self.tick()?;
            let reduced = match whnf_at_with(
                &remaining,
                remaining.root(),
                &context,
                self.budget.inference.whnf,
                &mut *self.cancelled,
            ) {
                WhnfOutcome::Complete(result) => result.term,
                WhnfOutcome::Inconclusive(stop) => {
                    return Err(InductiveVerdict::Inconclusive(
                        InductiveStop::TelescopeWhnf {
                            stop: Box::new(stop),
                        },
                    ));
                }
                WhnfOutcome::InternalFault(fault) => {
                    return Err(InductiveVerdict::InternalFault(
                        InductiveFault::TelescopeWhnf {
                            fault: Box::new(fault),
                        },
                    ));
                }
                WhnfOutcome::Refused(_) => return Ok(Telescope::Unreduced),
            };
            match reduced.node(reduced.root()) {
                Some(ExprNode::Forall {
                    binder_name,
                    binder_type,
                    body,
                    style,
                }) => {
                    // The pin takes every exposed binder (`while (is_pi(type))`).
                    if binders.len() == count {
                        return Ok(Telescope::Miscounted);
                    }
                    binders.push(Binder {
                        name: binder_name.clone(),
                        style: *style,
                        domain: self.piece(&reduced, *binder_type)?,
                    });
                    remaining = self.piece(&reduced, *body)?;
                }
                Some(ExprNode::Sort { .. }) => {
                    if binders.len() != count {
                        return Ok(Telescope::Miscounted);
                    }
                    let mut builder = StructuralTermBuilder::new();
                    let mut root = self.import(&mut builder, &reduced)?;
                    for binder in binders.iter().rev() {
                        let domain = self.import(&mut builder, &binder.domain)?;
                        root = builder.forall_name(&binder.name, binder.style, domain, root);
                    }
                    return self.finish(builder, root).map(Telescope::Exposed);
                }
                _ => return Ok(Telescope::Stuck),
            }
        }
    }
}

/// `term`'s telescope with its codomain in weak head normal form (no delta), or
/// `None` when nothing reduces or a required operation is unsupported. Callers
/// recheck every exposed function domain for positivity before classifying the
/// child. Only that classification uses this term: the constructor's written
/// field type is retained in the reconstructed minor and computation rule.
fn reduced_codomain(
    audit: &mut Audit<'_>,
    term: &WireExpr,
) -> Result<Option<WireExpr>, InductiveVerdict> {
    let mut binders = Vec::new();
    let mut tail = term.root();
    loop {
        audit.tick()?;
        match term.node(tail) {
            Some(ExprNode::Metadata { expression, .. }) => tail = *expression,
            Some(ExprNode::Forall {
                binder_name,
                binder_type,
                body,
                style,
            }) => {
                binders.push(Binder {
                    name: binder_name.clone(),
                    style: *style,
                    domain: audit.piece(term, *binder_type)?,
                });
                tail = *body;
            }
            _ => break,
        }
    }
    let result = match whnf_core_at_with(
        term,
        tail,
        &WhnfContext::default(),
        audit.budget.inference.whnf,
        &mut *audit.cancelled,
    ) {
        WhnfOutcome::Complete(result) => result,
        WhnfOutcome::Refused(_) => return Ok(None),
        WhnfOutcome::Inconclusive(stop) => {
            return Err(InductiveVerdict::Inconclusive(
                InductiveStop::TelescopeWhnf {
                    stop: Box::new(stop),
                },
            ));
        }
        WhnfOutcome::InternalFault(fault) => {
            return Err(InductiveVerdict::InternalFault(
                InductiveFault::TelescopeWhnf {
                    fault: Box::new(fault),
                },
            ));
        }
    };
    if result.reductions == 0 {
        return Ok(None);
    }
    let mut builder = StructuralTermBuilder::new();
    let mut root = audit.import(&mut builder, &result.term)?;
    for binder in binders.iter().rev() {
        let domain = audit.import(&mut builder, &binder.domain)?;
        root = builder.forall_name(&binder.name, binder.style, domain, root);
    }
    audit.finish(builder, root).map(Some)
}

/// Whether a single family whose WRITTEN telescope does not reach its result
/// sort after its parameters and indices is one the uniform route judges once
/// its telescope is read as the pin reads it (`Telescope`). The result must
/// pass the same sort gates the written route applies in
/// `admit_inductive_with`. `false` leaves every other route as it was.
pub(super) fn routes_by_reduction(
    environment: &ConstantEnvironment,
    inductive: &ConstantEntry,
    budget: AdmissionBudget,
    comparison: &mut StructuralComparisonControl,
    cancelled: &mut dyn FnMut() -> bool,
) -> Result<bool, InductiveVerdict> {
    let declaration = inductive.declaration();
    let Some(metadata) = declaration.inductive_metadata() else {
        return Ok(false);
    };
    let Some(count) = metadata
        .num_parameters()
        .checked_add(metadata.num_indices())
    else {
        return Ok(false);
    };
    let type_ = declaration.type_();
    if metadata.mutual() != std::slice::from_ref(inductive.name())
        || metadata.num_nested() != 0
        || count as usize > MAX_NONRECURSIVE_FIELDS
        || size(type_) > MAX_INDUCTIVE_EXPECTED_ARENA_UNITS
        || peel_binders_at(type_, type_.root(), count as usize)
            .is_some_and(|(_, tail)| is_sort_at(type_, tail))
    {
        return Ok(false);
    }
    let mut audit = Audit {
        safety: declaration.safety(),
        budget,
        comparison,
        cancelled,
    };
    match audit.reduced_telescope(environment, declaration, count as usize)? {
        Telescope::Exposed(reduced) => Ok(proposition_result(&reduced, count)
            || ((metadata.num_parameters() > 0
                || metadata.num_indices() > 0
                || metadata.is_reflexive()
                || !declaration.level_parameters().is_empty())
                && sort_result(&reduced, count))),
        // Definitive, unlike a stuck head: a completed reduction that exposes a
        // binder or a sort agrees with the pin's. The route refuses the claim.
        Telescope::Miscounted => Ok(true),
        // A stuck head may be this reducer's incompleteness; no answer here.
        Telescope::Stuck | Telescope::Unreduced => Ok(false),
    }
}

fn application(
    builder: &mut StructuralTermBuilder,
    name: &WireName,
    levels: &[WireName],
    parameters: usize,
    offset: usize,
) -> ExprId {
    let mut result = builder.constant(name, levels);
    for index in 0..parameters {
        let parameter = builder.bvar((parameters + offset - index - 1) as u32);
        result = builder.apply(result, parameter);
    }
    result
}

impl Shape<'_> {
    fn motive(
        &self,
        audit: &mut Audit<'_>,
        builder: &mut StructuralTermBuilder,
    ) -> Result<ExprId, InductiveVerdict> {
        let q = self.indices.len();
        let mut family = application(builder, self.name, self.levels, self.parameters.len(), q);
        for index in 0..q {
            let value = builder.bvar((q - index - 1) as u32);
            family = builder.apply(family, value);
        }
        let sort = match self.motive_universe {
            Some(level) => builder.sort_parameter(level),
            None => builder.sort_zero(),
        };
        let mut body = builder.forall("major", BinderStyle::Default, family, sort);
        for index in self.indices.iter().rev() {
            let domain = audit.import(builder, &index.domain)?;
            body = builder.forall_name(&index.name, index.style, domain, body);
        }
        Ok(body)
    }
    fn minor(
        &self,
        audit: &mut Audit<'_>,
        builder: &mut StructuralTermBuilder,
        index: usize,
    ) -> Result<ExprId, InductiveVerdict> {
        let ctor = &self.constructors[index];
        let f = ctor.fields.len();
        let r = ctor.recursive.len();
        let mut constructed = application(
            builder,
            ctor.entry.name(),
            self.levels,
            self.parameters.len(),
            1 + index + f + r,
        );
        for field in 0..f {
            let value = builder.bvar((f + r - field - 1) as u32);
            constructed = builder.apply(constructed, value);
        }
        let mut motive = builder.bvar((index + f + r) as u32);
        for result in &ctor.result_indices {
            let value = audit.relocated(builder, result, f, 1 + index, r)?;
            motive = builder.apply(motive, value);
        }
        let mut body = builder.apply(motive, constructed);
        for (ih, recursive) in ctor.recursive.iter().enumerate().rev() {
            let field = recursive.field;
            let arity = recursive.arguments.len();
            let mut motive = builder.bvar((index + f + ih + arity) as u32);
            for child_index in &recursive.indices {
                let value = audit.relocated_under(
                    builder,
                    child_index,
                    field,
                    1 + index,
                    f - field + ih,
                    arity,
                )?;
                motive = builder.apply(motive, value);
            }
            let mut value = builder.bvar((f + ih + arity - field - 1) as u32);
            for argument in 0..arity {
                let local = builder.bvar((arity - argument - 1) as u32);
                value = builder.apply(value, local);
            }
            let mut domain = builder.apply(motive, value);
            for (position, argument) in recursive.arguments.iter().enumerate().rev() {
                let ty = audit.relocated_under(
                    builder,
                    &argument.domain,
                    field,
                    1 + index,
                    f - field + ih,
                    position,
                )?;
                domain = builder.forall_name(&argument.name, argument.style, ty, domain);
            }
            body = builder.forall("ih", BinderStyle::Default, domain, body);
        }
        for (field, binder) in ctor.fields.iter().enumerate().rev() {
            // Insert motive + previous minors OUTSIDE all preceding fields.
            // A dependent field's references to those fields must not move.
            let domain = audit.shifted(builder, &binder.domain, 1 + index, field)?;
            body = builder.forall_name(&binder.name, binder.style, domain, body);
        }
        Ok(body)
    }
    fn recursor_type(
        &self,
        audit: &mut Audit<'_>,
        styles: &[BinderStyle],
    ) -> Result<WireExpr, InductiveVerdict> {
        let mut builder = StructuralTermBuilder::new();
        let n = self.constructors.len();
        let p = self.parameters.len();
        let q = self.indices.len();
        let mut motive = builder.bvar((n + q + 1) as u32);
        for index in 0..q {
            let value = builder.bvar((q - index) as u32);
            motive = builder.apply(motive, value);
        }
        let major = builder.bvar(0);
        let body = builder.apply(motive, major);
        let mut major_type = application(&mut builder, self.name, self.levels, p, 1 + n + q);
        for index in 0..q {
            let value = builder.bvar((q - index - 1) as u32);
            major_type = builder.apply(major_type, value);
        }
        let mut body = builder.forall("major", styles[p + n + q + 1], major_type, body);
        for (index, binder) in self.indices.iter().enumerate().rev() {
            let domain = audit.shifted(&mut builder, &binder.domain, n + 1, index)?;
            body = builder.forall_name(&binder.name, styles[p + n + 1 + index], domain, body);
        }
        for index in (0..n).rev() {
            let domain = self.minor(audit, &mut builder, index)?;
            body = builder.forall("minor", styles[p + 1 + index], domain, body);
        }
        let motive_type = self.motive(audit, &mut builder)?;
        body = builder.forall("motive", styles[p], motive_type, body);
        for (index, parameter) in self.parameters.iter().enumerate().rev() {
            let domain = audit.import(&mut builder, &parameter.domain)?;
            body = builder.forall_name(&parameter.name, styles[index], domain, body);
        }
        audit.finish(builder, body)
    }
    fn rule(
        &self,
        audit: &mut Audit<'_>,
        index: usize,
        recursor_name: &WireName,
    ) -> Result<WireExpr, InductiveVerdict> {
        let mut builder = StructuralTermBuilder::new();
        let ctor = &self.constructors[index];
        let n = self.constructors.len();
        let f = ctor.fields.len();
        let mut body = builder.bvar((f + n - index - 1) as u32);
        for field in 0..f {
            let value = builder.bvar((f - field - 1) as u32);
            body = builder.apply(body, value);
        }
        let mut levels: Vec<_> = self.motive_universe.into_iter().cloned().collect();
        levels.extend_from_slice(self.levels);
        for recursive in &ctor.recursive {
            let field = recursive.field;
            let arity = recursive.arguments.len();
            let mut call = application(
                &mut builder,
                recursor_name,
                &levels,
                self.parameters.len(),
                f + n + 1 + arity,
            );
            let motive = builder.bvar((f + n + arity) as u32);
            call = builder.apply(call, motive);
            for minor in 0..n {
                let value = builder.bvar((f + n + arity - minor - 1) as u32);
                call = builder.apply(call, value);
            }
            for child_index in &recursive.indices {
                let value = audit.relocated_under(
                    &mut builder,
                    child_index,
                    field,
                    n + 1,
                    f - field,
                    arity,
                )?;
                call = builder.apply(call, value);
            }
            let mut value = builder.bvar((f + arity - field - 1) as u32);
            for argument in 0..arity {
                let local = builder.bvar((arity - argument - 1) as u32);
                value = builder.apply(value, local);
            }
            call = builder.apply(call, value);
            for (position, argument) in recursive.arguments.iter().enumerate().rev() {
                let domain = audit.relocated_under(
                    &mut builder,
                    &argument.domain,
                    field,
                    n + 1,
                    f - field,
                    position,
                )?;
                call = builder.lambda_name(&argument.name, argument.style, domain, call);
            }
            body = builder.apply(body, call);
        }
        for (field, binder) in ctor.fields.iter().enumerate().rev() {
            let domain = audit.shifted(&mut builder, &binder.domain, n + 1, field)?;
            body = builder.lambda_name(&binder.name, binder.style, domain, body);
        }
        for minor in (0..n).rev() {
            let domain = self.minor(audit, &mut builder, minor)?;
            body = builder.lambda("minor", BinderStyle::Default, domain, body);
        }
        let motive = self.motive(audit, &mut builder)?;
        body = builder.lambda("motive", BinderStyle::Default, motive, body);
        for parameter in self.parameters.iter().rev() {
            let domain = audit.import(&mut builder, &parameter.domain)?;
            body = builder.lambda_name(&parameter.name, parameter.style, domain, body);
        }
        audit.finish(builder, body)
    }
}

/// A sound sufficient universe inequality, not a full solver. Both normalized
/// DAGs are independent checker values. imax a b is bounded above by max a b
/// and below by b; it is also monotone in both arguments. Keep these as
/// alternative sufficient proofs, rather than losing the zero case by always
/// replacing a left-hand imax with its max upper bound.
fn universe_within(
    required: &WireLevel,
    allowed: &WireLevel,
    audit: &mut Audit<'_>,
) -> Result<bool, InductiveVerdict> {
    audit.tick()?;
    let left = normalize(required).map_err(|_| overflow())?;
    let right = normalize(allowed).map_err(|_| overflow())?;
    if left.structurally_equals(&right) {
        return Ok(true);
    }
    let mut done = BTreeMap::new();
    let root = (left.root().index(), right.root().index());
    let mut pending = vec![(root, false)];
    while let Some(((l, r), exit)) = pending.pop() {
        audit.tick()?;
        if done.contains_key(&(l, r)) {
            continue;
        }
        if done.len().saturating_add(pending.len()) > MAX_INDUCTIVE_EXPECTED_ARENA_UNITS {
            return Err(arena_limit(done.len().saturating_add(pending.len())));
        }
        // Disjunction of conjunctions: every premise of ONE alternative must
        // hold. In particular, imax monotonicity needs BOTH argument bounds.
        let mut alternatives = Vec::new();
        let fixed = match (&left.nodes()[l], &right.nodes()[r]) {
            (NormalNode::Zero, _) => Some(true),
            (NormalNode::Parameter(a), NormalNode::Parameter(b)) if a == b => Some(true),
            (NormalNode::Meta(a), NormalNode::Meta(b)) if a == b => Some(true),
            (NormalNode::Succ(a), NormalNode::Succ(b)) => {
                alternatives.push(vec![(a.index(), b.index())]);
                None
            }
            (NormalNode::IMax(a, b), other) => {
                // Original sufficient upper bound remains available.
                alternatives.push(vec![(a.index(), r), (b.index(), r)]);
                match other {
                    NormalNode::IMax(c, d) => {
                        // If b = 0 the left is zero. Otherwise b <= d makes
                        // d positive, so both sides are ordinary maxima.
                        alternatives.push(vec![(a.index(), c.index()), (b.index(), d.index())]);
                        alternatives.push(vec![(l, d.index())]);
                    }
                    NormalNode::Max(c, d) => {
                        alternatives.push(vec![(l, c.index())]);
                        alternatives.push(vec![(l, d.index())]);
                    }
                    NormalNode::Succ(c) => {
                        // Only weaken the RIGHT side. Never strip a successor
                        // from the left: succ(imax a b) <= imax a b is false.
                        alternatives.push(vec![(l, c.index())]);
                    }
                    _ => {}
                }
                None
            }
            (NormalNode::Max(a, b), _) => {
                alternatives.push(vec![(a.index(), r), (b.index(), r)]);
                None
            }
            (_, NormalNode::Max(a, b)) => {
                alternatives.push(vec![(l, a.index())]);
                alternatives.push(vec![(l, b.index())]);
                None
            }
            (_, NormalNode::Succ(b) | NormalNode::IMax(_, b)) => {
                alternatives.push(vec![(l, b.index())]);
                None
            }
            _ => Some(false),
        };
        if let Some(value) = fixed {
            done.insert((l, r), value);
        } else if exit {
            let value = alternatives
                .iter()
                .any(|premises| premises.iter().all(|pair| done.get(pair) == Some(&true)));
            done.insert((l, r), value);
        } else {
            // Every edge decreases at least one of the two DAG indices. The
            // existing heap worklist, memo table and audit bound all branches.
            pending.push(((l, r), true));
            pending.extend(
                alternatives
                    .into_iter()
                    .rev()
                    .flat_map(|premises| premises.into_iter().rev())
                    .map(|pair| (pair, false)),
            );
        }
    }
    Ok(done.get(&root) == Some(&true))
}

pub(super) fn admit(
    environment: &ConstantEnvironment,
    declarations: &[ConstantEntry],
    inductive: &'_ ConstantEntry,
    budget: AdmissionBudget,
    environment_budget: EnvironmentBudget,
    comparison: &mut StructuralComparisonControl,
    cancelled: &mut dyn FnMut() -> bool,
) -> InductiveVerdict {
    let mut audit = Audit {
        safety: inductive.declaration().safety(),
        budget,
        comparison,
        cancelled,
    };
    match check(
        environment,
        declarations,
        inductive,
        environment_budget,
        &mut audit,
    ) {
        Ok(members) => InductiveVerdict::Admitted(InductiveAdmission { members }),
        Err(verdict) => verdict,
    }
}

#[allow(clippy::too_many_lines)]
fn check(
    environment: &ConstantEnvironment,
    declarations: &[ConstantEntry],
    inductive: &ConstantEntry,
    environment_budget: EnvironmentBudget,
    audit: &mut Audit<'_>,
) -> Result<Vec<WireName>, InductiveVerdict> {
    audit.tick()?;
    let name = inductive.name();
    let declaration = inductive.declaration();
    let metadata = declaration
        .inductive_metadata()
        .ok_or_else(|| constructor_error(name))?;
    if metadata.mutual() != std::slice::from_ref(name) {
        return Err(InductiveVerdict::Deferred(
            InductiveSupportLimit::MutualMetadata,
        ));
    }
    if metadata.num_nested() != 0 {
        return Err(InductiveVerdict::Deferred(InductiveSupportLimit::Nested {
            observed: metadata.num_nested(),
        }));
    }
    // No bound on the number of universe parameters: the pin keeps them as a
    // list (`m_lparams`, vendored `inductive.cpp:163`). The expected terms they
    // enter are bounded by `MAX_INDUCTIVE_EXPECTED_ARENA_UNITS`.
    let levels = declaration.level_parameters();
    let p = metadata.num_parameters() as usize;
    let q = metadata.num_indices() as usize;
    if p.saturating_add(q) > MAX_NONRECURSIVE_FIELDS {
        return Err(InductiveVerdict::Deferred(
            InductiveSupportLimit::FieldCount {
                observed: p.saturating_add(q),
                limit: MAX_NONRECURSIVE_FIELDS,
            },
        ));
    }
    let family_type = audit.family_telescope(environment, inductive, p + q)?;
    if !sort_result(&family_type, (p + q) as u32) {
        return Err(InductiveVerdict::Deferred(
            InductiveSupportLimit::ResultUniverse,
        ));
    }
    let n = metadata.constructors().len();
    if n > MAX_NONRECURSIVE_CONSTRUCTORS {
        return Err(InductiveVerdict::Deferred(
            InductiveSupportLimit::ConstructorCount {
                observed: n,
                limit: MAX_NONRECURSIVE_CONSTRUCTORS,
            },
        ));
    }
    if declarations.len() != n + 2 {
        return Err(InductiveVerdict::Rejected(
            InductiveRejection::DeclarationCount {
                observed: declarations.len(),
                expected: n + 2,
            },
        ));
    }
    let mut names = BTreeSet::new();
    let mut input_units = 0usize;
    for entry in declarations {
        audit.tick()?;
        if !names.insert(entry.name()) || environment.find(entry.name()).is_some() {
            return Err(InductiveVerdict::Rejected(
                InductiveRejection::NameAlreadyDeclared {
                    name: entry.name().clone(),
                },
            ));
        }
        input_units = input_units.saturating_add(size(entry.declaration().type_()));
        if input_units > MAX_INDUCTIVE_EXPECTED_ARENA_UNITS {
            return Err(arena_limit(input_units));
        }
        if let Some(rec) = entry.declaration().recursor_metadata() {
            // Validate cardinality before walking untrusted rule tables. The
            // bounded constructor count must also bound metadata-only work.
            if rec.rules().len() != n {
                return Err(recursor_error(entry.name()));
            }
            for rule in rec.rules() {
                audit.tick()?;
                input_units = input_units.saturating_add(size(rule.rhs()));
                if input_units > MAX_INDUCTIVE_EXPECTED_ARENA_UNITS {
                    return Err(arena_limit(input_units));
                }
            }
        }
    }
    if input_units > MAX_INDUCTIVE_EXPECTED_ARENA_UNITS {
        return Err(arena_limit(input_units));
    }
    declared_type_is_a_type(
        environment,
        name,
        declaration,
        &audit.budget,
        audit.cancelled,
    )
    .map_err(|v| map_member_preamble(name, v))?;
    let (parameters, index_tail) = audit.peel(&family_type, p)?;
    let (indices, result_sort) = audit.peel(&index_tail, q)?;
    let Some(ExprNode::Sort { level }) = result_sort.node(result_sort.root()) else {
        return Err(overflow());
    };
    let result_level = WireLevel::from_parts(result_sort.levels().to_vec(), *level);
    let normal_result = normalize(&result_level).map_err(|_| overflow())?;
    let proposition = explicit_normal_universe(&normal_result) == Some(0);
    let definitely_positive = positive_normal(&normal_result);
    let mut large_elimination = definitely_positive || n <= 1;
    let mut staged =
        stage_inductive_member(environment, inductive, environment_budget, audit.cancelled)?;
    let mut locals = Vec::new();
    for parameter in &parameters {
        audit.append_local(&mut locals, &parameter.domain)?;
    }
    let mut constructors = Vec::with_capacity(n);
    let mut seen_constructors = BTreeSet::new();
    let mut total_fields = 0usize;
    let mut occurrence_flags = (false, false);
    for (index, ctor_name) in metadata.constructors().iter().enumerate() {
        audit.tick()?;
        if !seen_constructors.insert(ctor_name) {
            return Err(InductiveVerdict::Rejected(
                InductiveRejection::RepeatedConstructor {
                    name: ctor_name.clone(),
                },
            ));
        }
        let entry = declarations
            .iter()
            .find(|entry| entry.name() == ctor_name)
            .ok_or_else(|| {
                InductiveVerdict::Rejected(InductiveRejection::ConstructorMissing {
                    name: ctor_name.clone(),
                })
            })?;
        let decl = entry.declaration();
        let cm = decl
            .constructor_metadata()
            .ok_or_else(|| constructor_error(ctor_name))?;
        let f = cm.num_fields() as usize;
        total_fields = total_fields.saturating_add(f);
        if total_fields > MAX_NONRECURSIVE_FIELDS {
            return Err(InductiveVerdict::Deferred(
                InductiveSupportLimit::FieldCount {
                    observed: total_fields,
                    limit: MAX_NONRECURSIVE_FIELDS,
                },
            ));
        }
        if decl.safety() != audit.safety
            || decl.level_parameters() != levels
            || cm.inductive() != name
            || cm.index() as usize != index
            || cm.num_parameters() as usize != p
        {
            return Err(constructor_error(ctor_name));
        }
        // This closed check rejects unknown/free names before generated local
        // identities are introduced for field-level universe checking.
        declared_type_is_a_type(&staged, ctor_name, decl, &audit.budget, audit.cancelled)
            .map_err(|v| map_member_preamble(ctor_name, v))?;
        let (ctor_params, field_tail) = audit.peel(decl.type_(), p)?;
        for (parameter, (actual, expected)) in ctor_params.iter().zip(&parameters).enumerate() {
            if !audit.parameter_domain_converts(
                &staged,
                &locals[..parameter],
                levels,
                ctor_name,
                parameter,
                &actual.domain,
                &expected.domain,
            )? {
                return Err(constructor_error(ctor_name));
            }
        }
        if peel_binders_at(&field_tail, field_tail.root(), f).is_none() {
            return Err(constructor_error(ctor_name));
        }
        let (fields, result) = audit.peel(&field_tail, f)?;
        let (recursive, reflexive) = audit.occurrence_flags(&fields, std::slice::from_ref(name))?;
        occurrence_flags.0 |= recursive;
        occurrence_flags.1 |= reflexive;
        let result_indices = audit
            .family_indices(&result, name, levels, p, f, q)?
            .ok_or_else(|| constructor_error(ctor_name))?;
        let mut field_locals = locals.clone();
        let mut recursive = Vec::new();
        for (field_index, field) in fields.iter().enumerate() {
            let mut reduced = None;
            loop {
                let domain = reduced.as_ref().unwrap_or(&field.domain);
                if let Some(child) =
                    audit.recursive_field(domain, name, levels, p, field_index, q)?
                {
                    recursive.push(child);
                    break;
                }
                let probe = ConstructorField {
                    source: domain,
                    name: &field.name,
                    style: field.style,
                    type_root: domain.root(),
                };
                if !field_mentions_inductive(&probe, name, audit.comparison, audit.cancelled)? {
                    break;
                }
                // Like the mutual route, retry classification after exposing
                // a head redex. Newly exposed binders must pass positivity too.
                if let Some(next) = reduced_codomain(audit, domain)? {
                    reduced = Some(next);
                } else if audit.safety == ConstantSafety::Safe {
                    return Err(InductiveVerdict::Deferred(InductiveSupportLimit::Recursive));
                } else {
                    break;
                }
            }
            let open = audit.open(&field.domain, &field_locals)?;
            let context =
                InferenceContext::new(field_locals.clone(), levels.to_vec(), staged.clone())
                    .map_err(|_| overflow())?;
            let facts = type_is_type_in_context(
                ctor_name,
                &open,
                &context,
                audit.checking_safety(),
                &audit.budget,
                audit.cancelled,
            )
            .map_err(|v| map_member_preamble(ctor_name, v))?;
            // Prop is impredicative: the witness field itself may live at any
            // universe. Any result sort that may be zero (`!definitely_positive`,
            // including `Sort u`) restricts large elimination to exposed/Prop fields.
            if !definitely_positive && n == 1 && facts.explicit_universe != Some(0) {
                let mut exposed = false;
                for index in &result_indices {
                    audit.tick()?;
                    if matches!(index.node(index.root()), Some(ExprNode::Bound { index })
                        if *index as usize == f - field_index - 1)
                    {
                        exposed = true;
                    }
                }
                large_elimination &= exposed;
            }
            if !proposition && !universe_within(&facts.universe, &result_level, audit)? {
                // The independent normalizer is deliberately incomplete. A
                // symbolic inequality it cannot establish is not a rejection.
                if facts.explicit_universe.is_some()
                    && normalize(&result_level)
                        .ok()
                        .and_then(|n| explicit_normal_universe(&n))
                        .is_some()
                {
                    return Err(constructor_error(ctor_name));
                }
                return Err(InductiveVerdict::Deferred(
                    InductiveSupportLimit::ResultUniverse,
                ));
            }
            audit.append_local(&mut field_locals, &field.domain)?;
        }
        staged = stage_inductive_member(&staged, entry, environment_budget, audit.cancelled)?;
        constructors.push(Constructor {
            entry,
            fields,
            recursive,
            result_indices,
        });
    }
    let (recursive, reflexive) = occurrence_flags;
    if metadata.is_reflexive() != reflexive || metadata.is_recursive() != recursive {
        return Err(constructor_error(name));
    }
    let rec_name = checker_child(name, "rec");
    let rec_entry = declarations
        .iter()
        .find(|e| e.name() == &rec_name)
        .ok_or_else(|| {
            InductiveVerdict::Rejected(InductiveRejection::RecursorMissing {
                name: rec_name.clone(),
            })
        })?;
    let rec_decl = rec_entry.declaration();
    let rec = rec_decl
        .recursor_metadata()
        .ok_or_else(|| recursor_error(&rec_name))?;
    let rec_levels = rec_decl.level_parameters();
    let level_policy = if large_elimination {
        rec_levels.len() == levels.len() + 1
            && &rec_levels[1..] == levels
            && !levels.contains(&rec_levels[0])
    } else {
        rec_levels == levels
    };
    let k_target = proposition && n == 1 && constructors[0].fields.is_empty();
    if rec_decl.safety() != audit.safety
        || !level_policy
        || rec.mutual() != std::slice::from_ref(name)
        || rec.num_parameters() as usize != p
        || rec.num_indices() as usize != q
        || rec.num_motives() != 1
        || rec.num_minors() as usize != n
        || rec.rules().len() != n
        || rec.k() != k_target
    {
        return Err(recursor_error(&rec_name));
    }
    let (binders, _) = peel_binders_at(rec_decl.type_(), rec_decl.type_().root(), p + n + q + 2)
        .ok_or_else(|| recursor_error(&rec_name))?;
    let styles: Vec<_> = binders.iter().map(|b| b.1).collect();
    let mut shape = Shape {
        name,
        levels,
        parameters,
        indices,
        constructors,
        motive_universe: if large_elimination {
            Some(&rec_levels[0])
        } else {
            None
        },
    };
    // All family/constructor checks above used their original annotated
    // domains. Only the newly generated eliminator locals shed annotations.
    audit.recursor_binders(&mut shape.parameters)?;
    audit.recursor_binders(&mut shape.indices)?;
    for constructor in &mut shape.constructors {
        audit.recursor_binders(&mut constructor.fields)?;
        for recursive in &mut constructor.recursive {
            audit.recursor_binders(&mut recursive.arguments)?;
        }
    }
    let expected = shape.recursor_type(audit, &styles)?;
    if !audit.equal(rec_decl.type_(), &expected)? {
        return Err(recursor_error(&rec_name));
    }
    declared_type_is_a_type(&staged, &rec_name, rec_decl, &audit.budget, audit.cancelled)
        .map_err(|v| map_member_preamble(&rec_name, v))?;
    for (index, rule) in rec.rules().iter().enumerate() {
        audit.tick()?;
        let ctor = &shape.constructors[index];
        if rule.constructor() != ctor.entry.name()
            || rule.num_fields() as usize != ctor.fields.len()
        {
            return Err(recursor_error(&rec_name));
        }
        let expected = shape.rule(audit, index, &rec_name)?;
        if !audit.equal(rule.rhs(), &expected)? {
            return Err(recursor_error(&rec_name));
        }
    }
    stage_inductive_member(&staged, rec_entry, environment_budget, audit.cancelled)?;
    let mut members = vec![name.clone()];
    members.extend(shape.constructors.iter().map(|c| c.entry.name().clone()));
    members.push(rec_name);
    Ok(members)
}

#[cfg(test)]
mod annotation_tests {
    use super::*;

    fn universe_id(index: usize) -> LevelId {
        LevelId::from_index(index).expect("small universe fixture")
    }

    fn compare_universes(
        nodes: &[LevelNode],
        left: usize,
        right: usize,
        comparisons: u64,
        cancelled: bool,
    ) -> Result<bool, InductiveVerdict> {
        let mut budget = AdmissionBudget::unlimited();
        budget.conversion.quick.max_comparisons = comparisons;
        let mut control = StructuralComparisonControl::new(budget.conversion.quick);
        let mut poll = || cancelled;
        let mut audit = Audit {
            safety: ConstantSafety::Safe,
            budget,
            comparison: &mut control,
            cancelled: &mut poll,
        };
        let left = WireLevel::from_parts(nodes.to_vec(), universe_id(left));
        let right = WireLevel::from_parts(nodes.to_vec(), universe_id(right));
        universe_within(&left, &right, &mut audit)
    }

    fn imax_universes() -> Vec<LevelNode> {
        vec![
            LevelNode::Zero,                                  // 0
            LevelNode::Parameter(checker_atom("u")),          // 1
            LevelNode::Parameter(checker_atom("v")),          // 2
            LevelNode::Parameter(checker_atom("w")),          // 3
            LevelNode::IMax(universe_id(1), universe_id(2)),  // 4: imax u v
            LevelNode::Succ(universe_id(4)),                  // 5
            LevelNode::Max(universe_id(4), universe_id(3)),   // 6
            LevelNode::Succ(universe_id(1)),                  // 7
            LevelNode::IMax(universe_id(7), universe_id(2)),  // 8
            LevelNode::Max(universe_id(1), universe_id(2)),   // 9
            LevelNode::Succ(universe_id(8)),                  // 10
            LevelNode::Meta(checker_atom("u")),               // 11
            LevelNode::IMax(universe_id(11), universe_id(2)), // 12
            LevelNode::IMax(universe_id(1), universe_id(3)),  // 13
            LevelNode::IMax(universe_id(1), universe_id(0)),  // 14
            LevelNode::Succ(universe_id(14)),                 // 15
        ]
    }

    #[test]
    fn imax_universe_bounds_keep_correlated_arguments_and_nested_reflexivity() {
        let nodes = imax_universes();
        for (left, right) in [
            (4, 5),  // imax u v <= succ (imax u v)
            (4, 6),  // imax u v <= max (imax u v) w
            (4, 8),  // imax u v <= imax (succ u) v
            (4, 10), // imax u v <= succ (imax (succ u) v)
            (2, 4),  // v <= imax u v: retain the original lower bound
            (4, 9),  // imax u v <= max u v: retain the original upper bound
            (14, 0), // imax u 0 = 0
            (0, 14),
        ] {
            assert!(
                compare_universes(&nodes, left, right, 100_000, false).unwrap(),
                "valid universe bound {left} <= {right} was lost"
            );
        }
    }

    #[test]
    fn imax_universe_bounds_refuse_successor_erasure_and_unrelated_variables() {
        let nodes = imax_universes();
        for (left, right) in [
            (5, 4),  // succ (imax u v) is not <= imax u v
            (5, 8),  // at u = v = 0 these sides are 1 and 0
            (9, 4),  // max u v is not <= imax u v when v = 0
            (1, 4),  // u is not an unconditional lower bound for imax u v
            (8, 4),  // monotonicity cannot be reversed
            (4, 13), // its second premise cannot be omitted
            (1, 11), // a parameter and a metavariable are distinct
            (4, 12), // its first premise cannot be omitted
            (15, 14),
        ] {
            assert!(
                !compare_universes(&nodes, left, right, 100_000, false).unwrap(),
                "invalid universe bound {left} <= {right} was accepted"
            );
        }
    }

    #[test]
    fn universe_bounds_keep_budget_and_cancellation_as_nonanswers() {
        let nodes = imax_universes();
        for (left, right) in [(4, 4), (4, 8), (5, 4)] {
            assert!(matches!(
                compare_universes(&nodes, left, right, 0, false),
                Err(InductiveVerdict::Inconclusive(InductiveStop::Structural(
                    QuickDefEqStop::Resource { .. }
                )))
            ));
            assert!(matches!(
                compare_universes(&nodes, left, right, 100_000, true),
                Err(InductiveVerdict::Inconclusive(InductiveStop::Structural(
                    QuickDefEqStop::Cancelled { .. }
                )))
            ));
        }
        assert!(matches!(
            compare_universes(&nodes, 4, 8, 2, false),
            Err(InductiveVerdict::Inconclusive(InductiveStop::Structural(
                QuickDefEqStop::Resource { .. }
            )))
        ));
        // An interrupted run leaves no persistent memoized answer.
        assert!(compare_universes(&nodes, 4, 8, 100_000, false).unwrap());
    }

    fn evaluate_universes(nodes: &[LevelNode], u: u64, v: u64) -> Vec<u64> {
        let mut values: Vec<u64> = Vec::with_capacity(nodes.len());
        for node in nodes {
            let value = match node {
                LevelNode::Zero => 0,
                LevelNode::Parameter(name) if name == &checker_atom("u") => u,
                LevelNode::Parameter(name) => {
                    assert_eq!(name, &checker_atom("v"));
                    v
                }
                LevelNode::Succ(child) => values[child.index()] + 1,
                LevelNode::Max(left, right) => {
                    std::cmp::max(values[left.index()], values[right.index()])
                }
                LevelNode::IMax(left, right) => {
                    if values[right.index()] == 0 {
                        0
                    } else {
                        std::cmp::max(values[left.index()], values[right.index()])
                    }
                }
                LevelNode::Meta(_) => unreachable!("closed two-parameter fixture"),
            };
            values.push(value);
        }
        values
    }

    #[test]
    fn accepted_universe_bounds_hold_in_a_bounded_numeric_model() {
        // This checks a finite model, not completeness of the inequality solver.
        // The numeric evaluator above is independent of the proof-search rules.
        let mut nodes = vec![
            LevelNode::Zero,
            LevelNode::Parameter(checker_atom("u")),
            LevelNode::Parameter(checker_atom("v")),
        ];
        for index in 0..3 {
            nodes.push(LevelNode::Succ(universe_id(index)));
        }
        for left in 0..3 {
            for right in 0..3 {
                nodes.push(LevelNode::Max(universe_id(left), universe_id(right)));
                nodes.push(LevelNode::IMax(universe_id(left), universe_id(right)));
            }
        }
        let first_layer = nodes.len();
        for index in 0..first_layer {
            nodes.push(LevelNode::Succ(universe_id(index)));
            nodes.push(LevelNode::Max(universe_id(index), universe_id(1)));
            nodes.push(LevelNode::IMax(universe_id(index), universe_id(2)));
        }
        let mut valuations = Vec::new();
        for u in 0..=3 {
            for v in 0..=3 {
                valuations.push(evaluate_universes(&nodes, u, v));
            }
        }
        for left in 0..nodes.len() {
            for right in 0..nodes.len() {
                if compare_universes(&nodes, left, right, 100_000, false).unwrap() {
                    for values in &valuations {
                        assert!(
                            values[left] <= values[right],
                            "universe bound {left} <= {right} fails numerically: {} > {}",
                            values[left],
                            values[right]
                        );
                    }
                }
            }
        }
    }

    fn normalize(
        term: WireExpr,
        comparisons: u64,
        cancelled: bool,
    ) -> Result<WireExpr, InductiveVerdict> {
        let mut budget = AdmissionBudget::unlimited();
        budget.conversion.quick.max_comparisons = comparisons;
        let mut control = StructuralComparisonControl::new(budget.conversion.quick);
        let mut poll = || cancelled;
        let mut audit = Audit {
            safety: ConstantSafety::Safe,
            budget,
            comparison: &mut control,
            cancelled: &mut poll,
        };
        let mut binders = vec![Binder {
            name: checker_atom("x"),
            style: BinderStyle::Default,
            domain: term,
        }];
        audit.recursor_binders(&mut binders)?;
        Ok(binders.remove(0).domain)
    }

    fn applied(name: &WireName, arity: usize, layers: usize) -> WireExpr {
        let mut builder = StructuralTermBuilder::new();
        if layers == 0 {
            let root = builder.sort_one();
            return builder.finish(root).unwrap();
        }
        let head = builder.constant(name, &[]);
        let mut root = builder.sort_one();
        for _ in 0..layers {
            let mut application = head;
            for position in 0..arity {
                let argument = if position == 0 {
                    root
                } else {
                    builder.sort_zero()
                };
                application = builder.apply(application, argument);
            }
            root = application;
        }
        builder.finish(root).unwrap()
    }

    #[test]
    fn only_exact_root_annotation_names_and_arities_are_consumed() {
        for name in ["outParam", "semiOutParam", "optParam", "autoParam"] {
            let expected_arity = if matches!(name, "outParam" | "semiOutParam") {
                1
            } else {
                2
            };
            for arity in 0..=3 {
                let original = applied(&checker_atom(name), arity, 1);
                let actual = normalize(original.clone(), 1000, false).unwrap();
                let expected = if arity == expected_arity {
                    applied(&checker_atom(name), arity, 0)
                } else {
                    original
                };
                assert!(
                    matches!(actual.node(actual.root()), Some(ExprNode::Sort { .. }))
                        == (arity == expected_arity)
                );
                assert_eq!(actual, expected);
            }
            let foreign = applied(
                &checker_child(&checker_atom("User"), name),
                expected_arity,
                1,
            );
            assert_eq!(normalize(foreign.clone(), 1000, false).unwrap(), foreign);
        }
    }

    #[test]
    fn annotation_chains_keep_cancellation_and_budget_stops_as_nonanswers() {
        let name = checker_atom("outParam");
        let chain = applied(&name, 1, 128);
        assert_eq!(
            normalize(chain.clone(), 1000, false).unwrap(),
            applied(&name, 1, 0)
        );
        assert!(matches!(
            normalize(chain.clone(), 4, false),
            Err(InductiveVerdict::Inconclusive(InductiveStop::Structural(
                QuickDefEqStop::Resource { .. }
            )))
        ));
        assert!(matches!(
            normalize(chain, 1000, true),
            Err(InductiveVerdict::Inconclusive(InductiveStop::Structural(
                QuickDefEqStop::Cancelled { .. }
            )))
        ));
    }
}

#[cfg(test)]
mod parameter_domain_tests {
    use super::*;

    /// `Type`, i.e. `Sort 1`.
    fn type_zero() -> WireExpr {
        WireExpr::from_parts(
            vec![ExprNode::Sort {
                level: LevelId::from_index(1).expect("the second level id"),
            }],
            vec![LevelNode::Zero, LevelNode::Succ(LevelId::ZERO)],
            ExprId::ZERO,
        )
    }

    /// `Prop`, i.e. `Sort 0`.
    fn prop() -> WireExpr {
        WireExpr::from_parts(
            vec![ExprNode::Sort {
                level: LevelId::ZERO,
            }],
            vec![LevelNode::Zero],
            ExprId::ZERO,
        )
    }

    fn constant(text: &str) -> WireExpr {
        WireExpr::from_parts(
            vec![ExprNode::Constant {
                name: checker_atom(text),
                levels: crate::wire::SmallLevels::new(),
            }],
            Vec::new(),
            ExprId::ZERO,
        )
    }

    /// Two unrelated types, `A B : Type`.
    fn environment() -> ConstantEnvironment {
        let axiom = |text: &str| {
            ConstantEntry::new(
                checker_atom(text),
                ConstantDeclaration::header(
                    Vec::new(),
                    type_zero(),
                    ConstantKind::Axiom,
                    ConstantSafety::Safe,
                ),
            )
        };
        match ConstantEnvironment::build(
            vec![axiom("A"), axiom("B")],
            EnvironmentBudget::unlimited(),
        ) {
            EnvironmentOutcome::Complete { environment, .. } => environment,
            other => panic!("the test environment must build: {other:?}"),
        }
    }

    fn compare(
        environment: &ConstantEnvironment,
        actual: &WireExpr,
        expected: &WireExpr,
    ) -> Result<bool, InductiveVerdict> {
        let budget = AdmissionBudget::unlimited();
        let mut control = StructuralComparisonControl::new(budget.conversion.quick);
        let mut poll = || false;
        let mut audit = Audit {
            safety: ConstantSafety::Safe,
            budget,
            comparison: &mut control,
            cancelled: &mut poll,
        };
        audit.parameter_domain_converts(
            environment,
            &[],
            &[],
            &checker_atom("mk"),
            0,
            actual,
            expected,
        )
    }

    /// The soundness half of fln-aemn. The pin refuses a constructor whose
    /// parameter domain does not convert with the family's ("does not match
    /// inductive datatypes parameters", vendored `inductive.cpp:430-432`); the
    /// route turns `false` here into `ConstructorShape`.
    ///
    /// Admission cannot reach these answers: a constructor's own type is checked
    /// first (`declared_type_is_a_type`), and its result `I p1 … pn …`
    /// type-checks only when each domain already converts with the family's.
    /// So the comparison is tested directly. Without this, a conversion that
    /// came back unequal and was accepted anyway would go unseen.
    #[test]
    fn a_parameter_domain_that_does_not_convert_with_the_familys_is_refused() {
        let environment = environment();
        // `Type` against `Prop`: the untyped converter refutes it.
        assert!(
            matches!(compare(&environment, &type_zero(), &prop()), Ok(false)),
            "Type and Prop must not convert"
        );
        // Two unrelated types: the untyped converter defers and the typed lane,
        // which is sufficient only, cannot equate them. Not admitted either way.
        assert!(
            matches!(
                compare(&environment, &constant("A"), &constant("B")),
                Err(InductiveVerdict::Deferred(
                    InductiveSupportLimit::ParameterConversion { parameter: 0, .. }
                ))
            ),
            "an undecided pair is a typed non-answer"
        );
        // The control: a domain converts with itself.
        assert!(matches!(
            compare(&environment, &constant("A"), &constant("A")),
            Ok(true)
        ));
    }
}
