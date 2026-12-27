//! Local functions close over their lexical context as ordinary checked terms.
//! Structural `let rec` uses the declaration recursor compiler, on the same
//! heap worklist as nonrecursive lets. Closure values remain opaque until the
//! owner is complete; the source engine separately admits their lifted names.
use super::*;
use std::collections::HashSet;

pub(super) mod inference;
pub(super) mod lifting;
mod well_founded;

/// A local recursive value is checked before its continuation, but remains
/// opaque until the enclosing declaration has finished elaborating. Captures
/// are explicit arguments to its metavariable, so closing an enclosing let or
/// lambda cannot leave hidden free variables in the deferred value.
#[derive(Clone)]
pub(super) struct Deferred {
    pub id: MVarId,
    pub value: Typed,
    pub captures: Vec<LocalDecl>,
    pub lift_name: Option<Name>,
    pub lift_context: LocalContext,
    pub partial_marker: Option<FVarId>,
    pub capture_names: std::collections::HashMap<FVarId, Name>,
    pub attributes: scope::simp::LocalAttributes,
    /// The compiler body of a function justified by well-founded recursion. Such a
    /// function is irreducible, so it becomes a constant of its own before its owner
    /// (`well_founded.rs`) and is never inlined into it.
    pub well_founded: Option<recursion::WellFoundedExecutable>,
}

#[derive(Clone)]
pub(super) struct Binding<'a> {
    pub name: Name,
    pub identifier: &'a Syntax,
    pub opaque: bool,
    pub recursive: bool,
    pub parameters: &'a Syntax,
    pub annotation: Option<&'a Syntax>,
    pub value: &'a Syntax,
    pub body: &'a Syntax,
    pub termination: Option<recursion::TerminationHint<'a>>,
    pub attributes: scope::simp::LocalAttributes,
}

#[derive(Clone)]
pub(super) struct Build<'a> {
    pub binding: Binding<'a>,
    pub expected: Option<Expr>,
    pub result_type: Option<Expr>,
    /// Written `: T` annotation preserved before opening leading lambdas/equations,
    /// so closing the local function keeps declared binder names and implicitness.
    written_result_type: Option<Expr>,
    pub value_syntax: &'a Syntax,
    pub checkpoint: Option<usize>,
    pub lift_name: Option<Name>,
    outer_parent: Option<Name>,
    outer_local_self: Option<FVarId>,
    parameters: Vec<LocalDecl>,
    header_parameters: usize,
    lambdas: Vec<binders::Telescope<'a>>,
    saved: LocalContext,
    outer_recursion: Option<recursion::Recursion>,
    pub marker: Option<FVarId>,
    pub partial: bool,
    /// Original match columns and their header positions, before matrix lowering.
    matched_columns: Vec<(usize, usize)>,
    generalized_parameters: HashSet<usize>,
    /// A whole-body below/brecOn candidate, with no selected source match.
    pub course_parameter: Option<usize>,
    /// The candidate that justifies the function by a decreasing measure.
    pub well_founded: bool,
    /// The compiler body the completed well-founded candidate leaves.
    pub executable: Option<recursion::WellFoundedExecutable>,
    /// Precomputed original-body obligation captured when `Candidate::Nonrecursive`
    /// elaborated a self-contained recursive body, reused by subsequent course candidates.
    pub precomputed_obligation: Option<Typed>,
    /// A recursive local whose result type is omitted (`let rec go (i : Nat) := …`).
    pub omitted: Option<recursion::OmittedResult>,
    /// Whether `open_local_recursive_lambdas` has already inspected `value_syntax`.
    pub lambdas_opened: bool,
    /// True when elaborating the recursive body after its continuation already ran.
    pub replaying_continuation: bool,
}

/// A recursive local with incomplete parameter types suspended until its
/// continuation constrains its signature from call sites.
pub(super) struct RecursiveReplay<'a> {
    pub build: Build<'a>,
    pub placeholder: MVarId,
    pub type_: Expr,
}

impl Build<'_> {
    pub(super) fn parameters(&self) -> &[LocalDecl] {
        &self.parameters
    }
}

/// Like tactic choices, structural candidates live on the driver's flat stack.
/// Restoring a candidate restores semantic state, never spent work. The first
/// candidate is an ordinary (possibly nonrecursive) local function; only an
/// actual surviving self-reference causes structural candidates to be tried.
pub(super) struct Checkpoint<'a> {
    context: Box<Context>,
    build: Build<'a>,
    candidates: Vec<Candidate>,
    next: usize,
    generalized_parameters: HashSet<usize>,
    precomputed_obligation: Option<Typed>,
    source_body_complete: bool,
    pub tasks: usize,
    pub values: usize,
}

#[derive(Clone, Copy)]
enum Candidate {
    Nonrecursive,
    Primitive { column: usize, decreasing: usize },
    Course { decreasing: usize },
    WellFounded,
}

impl Candidate {
    fn decreasing(self) -> Option<usize> {
        match self {
            Self::Nonrecursive | Self::WellFounded => None,
            Self::Primitive { decreasing, .. } | Self::Course { decreasing } => Some(decreasing),
        }
    }
}

fn prepared<'a>(
    context: &mut Context,
    mut syntax: &'a Syntax,
) -> Result<&'a Syntax, NatDefinitionElabError> {
    while let Some(inner) = parenthesized_inner(syntax)? {
        context.tick()?;
        syntax = inner;
    }
    Ok(syntax)
}

fn original<'a>(
    context: &mut Context,
    syntax: &'a Syntax,
) -> Result<&'a Syntax, NatDefinitionElabError> {
    let syntax = prepared(context, syntax)?;
    if let Syntax::Node { kind, args, .. } = syntax
        && kind == &parser_kind(&["Term", "localRecValue"])
    {
        return args
            .first()
            .ok_or_else(|| failure(SourceInferenceError::Scope));
    }
    Ok(syntax)
}

impl<'a> Checkpoint<'a> {
    pub fn new(
        context: &mut Context,
        mut build: Build<'a>,
        tasks: usize,
        values: usize,
    ) -> Result<Self, NatDefinitionElabError> {
        context.open_local_recursive_lambdas(&mut build)?;
        let mut candidates = vec![Candidate::Nonrecursive];
        if build.partial {
            if !matches!(
                build.binding.termination,
                None | Some(recursion::TerminationHint::Automatic)
            ) {
                return Err(NatDefinitionElabError::UnexpectedSyntax {
                    expected: "no termination hint on a partial local function",
                });
            }
            return Ok(Self {
                context: Box::new(context.clone()),
                build,
                candidates,
                next: 0,
                generalized_parameters: HashSet::new(),
                precomputed_obligation: None,
                source_body_complete: false,
                tasks,
                values,
            });
        }
        // The pin's `addPreDefinitions` goes straight to well-founded recursion for a
        // written measure or `decreasing_by`; without a hint it tries structural
        // recursion first.
        if let Some(recursion::TerminationHint::WellFounded { .. }) = &build.binding.termination {
            candidates.push(Candidate::WellFounded);
            return Ok(Self {
                context: Box::new(context.clone()),
                build,
                candidates,
                next: 0,
                generalized_parameters: HashSet::new(),
                precomputed_obligation: None,
                source_body_complete: false,
                tasks,
                values,
            });
        }
        let body = original(context, build.value_syntax)?;
        let prepared = prepared(context, build.value_syntax)?;
        let mut primitive_candidates = Vec::new();
        let mut course_candidates = Vec::new();
        let mut seen_course = HashSet::new();
        let has_course =
            |context: &mut Context, decreasing: usize| -> Result<bool, NatDefinitionElabError> {
                let type_ = context.whnf(&build.parameters[decreasing].type_)?;
                let (head, _) = context.course_spine(&type_)?;
                let ExprNode::Const { name, .. } = head.node() else {
                    return Ok(false);
                };
                let single_family = matches!(
                    context.txn.env.find(name),
                    Some(fln_env::constants::ConstantInfo::Induct(family)) if family.all.len() == 1
                );
                Ok(single_family
                    && context.is_auxiliary_recursor(&Name::str(name.clone(), "brecOn"))?)
            };
        match context.recursion_columns(&build.parameters, body) {
            Ok(columns) => {
                build.matched_columns = columns;
                for &(column, decreasing) in &build.matched_columns {
                    context.tick()?;
                    if let Syntax::Node { kind, args, .. } = prepared
                        && kind == &parser_kind(&["Term", "localRecValue"])
                        && args
                            .get(column + 2)
                            .ok_or_else(|| failure(SourceInferenceError::Scope))?
                            .is_missing()
                    {
                        // Matrix preprocessing already proved this column has
                        // no structural split. It cannot rescue a failing real
                        // candidate and must not replace its termination error
                        // with the absent candidate's RootMatchRequired.
                        continue;
                    }
                    if seen_course.insert(decreasing) && has_course(context, decreasing)? {
                        course_candidates.push(Candidate::Course { decreasing });
                    }
                    primitive_candidates.push(Candidate::Primitive { column, decreasing });
                }
            }
            Err(NatDefinitionElabError::Inference(SourceInferenceError::Recursion(
                recursion::RecursionError::RootMatchRequired,
            ))) => {}
            Err(problem) => return Err(problem),
        }
        // Try course-of-values (`brecOn` + `<fn>._f`) ahead of primitive `.rec` so local
        // recursive definitions match Lean's `Structural/Main.lean` lowering when `brecOn`
        // exists, while keeping primitive `.rec` as fallback when `brecOn` is absent or fails.
        for decreasing in 0..build.parameters.len() {
            context.tick()?;
            if seen_course.insert(decreasing) && has_course(context, decreasing)? {
                course_candidates.push(Candidate::Course { decreasing });
            }
        }
        candidates.extend(course_candidates);
        candidates.extend(primitive_candidates);
        // A bounded source seed without the imported fixpoint keeps the structural
        // diagnostic, as a top-level definition does.
        if matches!(
            build.binding.termination,
            Some(recursion::TerminationHint::Automatic)
        ) && context
            .txn
            .env
            .contains(&Name::from_components(["WellFounded", "Nat", "fix"]))
        {
            candidates.push(Candidate::WellFounded);
        }
        Ok(Self {
            context: Box::new(context.clone()),
            build,
            candidates,
            next: 0,
            generalized_parameters: HashSet::new(),
            precomputed_obligation: None,
            source_body_complete: false,
            tasks,
            values,
        })
    }
    pub fn begin(&mut self, index: usize) -> (Build<'a>, Option<usize>) {
        let candidate = self.candidates[self.next];
        self.next += 1;
        let mut build = self.build.clone();
        build.checkpoint = Some(index);
        build.generalized_parameters = self.generalized_parameters.clone();
        let column = match candidate {
            Candidate::Nonrecursive => None,
            Candidate::Primitive { column, .. } => Some(column),
            Candidate::Course { decreasing } => {
                build.course_parameter = Some(decreasing);
                build.precomputed_obligation = self.precomputed_obligation.clone();
                None
            }
            Candidate::WellFounded => {
                build.well_founded = true;
                None
            }
        };
        (build, column)
    }
    pub fn restore(&self, context: &mut Context) {
        let spent = context.txn.budget.heartbeats_consumed;
        let proof_cache = context.private_proof_cache.clone();
        *context = (*self.context).clone();
        context.txn.budget.heartbeats_consumed = spent;
        context.private_proof_cache = proof_cache;
    }

    pub fn complete_source_body(&mut self) {
        self.source_body_complete |= self.next == 1;
    }

    /// Capture the already-elaborated original body from `Candidate::Nonrecursive`
    /// when it failed only because of a self-reference and produced a self-contained
    /// closed body (no new env constants, deferred local functions, pending equations,
    /// or unresolved metavariables). Subsequent `Candidate::Course` attempts reuse
    /// this obligation instead of re-elaborating the entire body a second time.
    pub fn cache_nonrecursive_obligation(
        &mut self,
        context: &mut Context,
        build: &Build<'_>,
        value: &Typed,
    ) -> Result<(), NatDefinitionElabError> {
        if self.next != 1
            || self.precomputed_obligation.is_some()
            || build.partial
            || build.omitted.is_some()
        {
            return Ok(());
        }
        let Some(marker) = &build.marker else {
            return Ok(());
        };
        if context.txn.env.len() != self.context.txn.env.len()
            || context.deferred_local_functions.len() != self.context.deferred_local_functions.len()
        {
            return Ok(());
        }
        context.flush(false)?;
        if !context.equations.is_empty()
            || !context.postponed_tactics.is_empty()
            || !context.postponed_eliminators.is_empty()
        {
            return Ok(());
        }
        let flushed_val = context.instantiate(&value.value)?;
        let flushed_ty = context.instantiate(build.result_type.as_ref().unwrap_or(&value.type_))?;
        if !context.elimination_reads(&flushed_val)?.contains(marker)
            || context.elimination_reads(&flushed_ty)?.contains(marker)
        {
            return Ok(());
        }
        let Some(marker_decl) = context.txn.lctx.find(marker).cloned() else {
            return Ok(());
        };
        let domain = context.instantiate(&marker_decl.type_)?;
        if flushed_val.has_expr_mvar()
            || flushed_val.has_level_mvar()
            || flushed_ty.has_expr_mvar()
            || flushed_ty.has_level_mvar()
            || domain.has_expr_mvar()
            || domain.has_level_mvar()
        {
            return Ok(());
        }
        let abs_val = flushed_val
            .abstract_fvar(marker, 0)
            .map_err(|_| failure(SourceInferenceError::Scope))?;
        let abs_ty = flushed_ty
            .abstract_fvar(marker, 0)
            .map_err(|_| failure(SourceInferenceError::Scope))?;
        let obligation = context.original_body_obligation(domain, abs_val, abs_ty)?;
        self.precomputed_obligation = Some(obligation);
        Ok(())
    }

    /// The pin elaborates the local body's tactics before checking its recursion.
    /// An internal candidate replay can open a different telescope for that same
    /// body after the source pass has already recorded its raw observations.
    pub fn start_trace_replay(&self, context: &mut Context) {
        context.trace_local_function_replay |= self.source_body_complete;
    }

    pub fn end_trace_replay(&self, context: &mut Context) {
        context.trace_local_function_replay = self.context.trace_local_function_replay;
    }

    pub fn retry(&mut self, problem: &NatDefinitionElabError) -> bool {
        if let NatDefinitionElabError::Inference(SourceInferenceError::Recursion(
            recursion::RecursionError::GeneralizeParameter { owner, positions },
        )) = problem
        {
            if let Some(candidate) = self
                .next
                .checked_sub(1)
                .and_then(|index| self.candidates.get(index))
                && let Some(decreasing) = candidate.decreasing()
                && owner == &self.build.parameters[decreasing].id
                && !positions.is_empty()
                && positions.iter().all(|&position| {
                    if matches!(candidate, Candidate::Course { .. }) {
                        position != decreasing && position < self.build.parameters.len()
                    } else {
                        position < decreasing
                    }
                })
                && positions
                    .iter()
                    .any(|position| !self.generalized_parameters.contains(position))
            {
                // Rebuild the same candidate with a strictly larger mask.
                // A request for an enclosing function must propagate to it.
                self.generalized_parameters
                    .extend(positions.iter().copied());
                self.next -= 1;
                return true;
            }
            return false;
        }
        self.generalized_parameters.clear();
        retryable(problem) && self.next < self.candidates.len()
    }
}

pub(super) fn retryable(problem: &NatDefinitionElabError) -> bool {
    matches!(
        problem,
        NatDefinitionElabError::Inference(SourceInferenceError::Recursion(
            recursion::RecursionError::NotDecreasing
                | recursion::RecursionError::ChangedParameter
                | recursion::RecursionError::ChangedIndex
                | recursion::RecursionError::RootMatchRequired
                | recursion::RecursionError::ExplicitParameterRequired
                | recursion::RecursionError::PartialApplication
        ))
    )
}

impl Context {
    pub(super) fn defer_local_function(
        &mut self,
        value: Typed,
        lift_name: Option<Name>,
        partial_marker: Option<FVarId>,
        attributes: scope::simp::LocalAttributes,
        well_founded: Option<recursion::WellFoundedExecutable>,
    ) -> Result<Typed, NatDefinitionElabError> {
        let locals = self.txn.lctx.decls().to_vec();
        let mut capture_names = std::collections::HashMap::new();
        if partial_marker.is_some() {
            // Matrix aliases resolve to the physical field's identity. Keep
            // its source label before leaving this branch, so a generated
            // numeric column name cannot become the helper's public binder.
            // Existing source parameters keep their own names.
            let generated = |name: &Name| {
                name.is_anonymous()
                    || matches!(name.erase_macro_scopes().leaf_view(), LeafView::Num(_))
            };
            for alias in &locals {
                self.tick()?;
                if generated(&alias.user_name) {
                    continue;
                }
                if let Some(value) = self.matrix_aliases.get(&alias.id)
                    && let ExprNode::FVar { id } = value.node()
                    && let Some(field) = self.txn.lctx.find(id)
                    && generated(&field.user_name)
                {
                    capture_names.insert(id.clone(), alias.user_name.clone());
                }
            }
        }
        let mut reads = self.elimination_reads(&value.value)?;
        reads.extend(self.elimination_reads(&value.type_)?);
        let mut captures = Vec::new();
        for local in locals.iter().rev() {
            self.tick()?;
            if partial_marker.is_some() || reads.contains(&local.id) {
                reads.extend(self.elimination_reads(&local.type_)?);
                if let Some(value) = &local.value {
                    reads.extend(self.elimination_reads(value)?);
                }
                captures.push(local.clone());
            }
        }
        captures.reverse();
        let mut type_ = self.instantiate(&value.type_)?;
        for local in captures.iter().rev() {
            self.tick()?;
            type_ = Expr::forall_e(
                local.user_name.clone(),
                self.instantiate(&local.type_)?,
                type_
                    .abstract_fvar(&local.id, 0)
                    .map_err(|_| failure(SourceInferenceError::Scope))?,
                local.binder_info,
            );
        }
        let name = self.fresh_name()?;
        let id = MVarId(name.clone());
        self.txn.mvars.declare(
            id.clone(),
            name,
            type_,
            LocalContext::new(),
            MetavarKind::SyntheticOpaque,
            0,
            None,
        );
        let mut reference = Expr::mvar(id.clone());
        for local in &captures {
            self.tick()?;
            reference = Expr::app(reference, Expr::fvar(local.id.clone()));
        }
        let type_ = value.type_.clone();
        let lift_context = self.txn.lctx.clone();
        self.deferred_local_functions.push(Deferred {
            id,
            value,
            captures,
            lift_name,
            lift_context,
            partial_marker,
            capture_names,
            attributes,
            well_founded,
        });
        Ok(Typed {
            value: reference,
            type_,
        })
    }

    /// The pin assigns let-rec metavariables while forming the enclosing
    /// declaration's closure (`MutualClosure.mkLetRecClosures`), after its
    /// header and body constraints have already been checked. Assignment here
    /// grants no admission authority: the resulting closed declaration still
    /// passes the ordinary kernel and independent checker.
    pub(super) fn complete_local_functions(&mut self) -> Result<(), NatDefinitionElabError> {
        // A well-founded local's own body completes only the functions it contains.
        let first = self.local_function_lifting.first_deferred;
        if self.deferred_local_functions.len() <= first {
            return Ok(());
        }
        self.resolve_instances(true)?;
        self.flush(true)?;
        let deferred = self.deferred_local_functions.split_off(first);
        for pending in deferred {
            self.tick()?;
            if pending.well_founded.is_some() && !self.local_function_lifting.inspecting {
                // It becomes a constant once the declaration's universes are known.
                self.deferred_local_functions.push(pending);
                continue;
            }
            if pending.partial_marker.is_some() {
                // The parent and every helper close together, after all
                // delayed body constraints have settled. Inlining here would
                // erase the dependency graph or expose a recursive proof.
                self.deferred_local_functions.push(pending);
                continue;
            }
            let mut value = self.instantiate(&pending.value.value)?;
            for local in pending.captures.iter().rev() {
                self.tick()?;
                value = Expr::lam(
                    local.user_name.clone(),
                    self.instantiate(&local.type_)?,
                    value
                        .abstract_fvar(&local.id, 0)
                        .map_err(|_| failure(SourceInferenceError::Scope))?,
                    local.binder_info,
                );
            }
            if pending.well_founded.is_some() {
                // Only a temporary view gets here; nothing is lifted from it.
            } else if let Some(name) = pending.lift_name {
                self.local_function_lifting.closed.push(lifting::Closed {
                    name,
                    term: pending.value,
                    context: pending.lift_context,
                    attributes: pending.attributes,
                });
            } else if pending.attributes.reducibility.is_some() || pending.attributes.inlining {
                let mut closed_type = self.instantiate(&pending.value.type_)?;
                for local in pending.captures.iter().rev() {
                    self.tick()?;
                    closed_type = Expr::forall_e(
                        local.user_name.clone(),
                        self.instantiate(&local.type_)?,
                        closed_type
                            .abstract_fvar(&local.id, 0)
                            .map_err(|_| failure(SourceInferenceError::Scope))?,
                        local.binder_info,
                    );
                }
                if !closed_type.has_fvar()
                    && !closed_type.has_loose_bvars()
                    && let Some(sort) = self.known_type(&closed_type)?
                    && matches!(self.whnf(&sort)?.node(), ExprNode::Sort { level } if level.is_always_zero())
                {
                    return Err(NatDefinitionElabError::UnexpectedSyntax {
                        expected: "reducibility or inlining attribute on a data local definition",
                    });
                }
            }
            self.txn
                .mvars
                .assign(pending.id, value, AssignmentJustification::UserGiven)
                .map_err(|_| failure(SourceInferenceError::Scope))?;
        }
        Ok(())
    }

    /// Freeze a public signature using only closures elaborated in its public
    /// predecessor. Its proof still sees the original opaque metavariables.
    /// Universe assignments and spent work remain shared across this boundary;
    /// only the temporary disclosure of local function values is restored.
    pub(super) fn with_closed_local_function_header<T>(
        &mut self,
        freeze: impl FnOnce(&mut Context) -> Result<T, NatDefinitionElabError>,
    ) -> Result<T, NatDefinitionElabError> {
        if self.deferred_local_functions.is_empty() {
            return freeze(self);
        }
        let mvars = self.txn.mvars.clone();
        let deferred = self.deferred_local_functions.clone();
        let lifting = self.local_function_lifting.clone();
        self.local_function_lifting.inspecting = true;
        let result = self.complete_local_functions().and_then(|()| freeze(self));
        self.txn.mvars = mvars;
        self.deferred_local_functions = deferred;
        self.local_function_lifting = lifting;
        result
    }

    pub(super) fn start_local_function<'a>(
        &mut self,
        binding: Binding<'a>,
        expected: Option<Expr>,
    ) -> Result<Build<'a>, NatDefinitionElabError> {
        let lift_name = if binding.recursive {
            self.reserve_local_function_name(&binding.name, binding.identifier)?
        } else {
            None
        };
        if let Some(name) = &lift_name {
            let body = original(self, binding.value)?;
            self.local_function_lifting
                .body_syntaxes
                .insert(name.clone(), body.clone());
        }
        let outer_parent = self.local_function_lifting.parent.clone();
        let outer_local_self = self.local_function_lifting.active_local_self.clone();
        let partial = binding.recursive && self.collect_partial_locals();
        let saved = self.txn.lctx.clone();
        let parameters = self.bind_parameters(binding.parameters)?;
        let header_parameters = parameters.len();
        // A recursive local may omit its result type, as a recursive definition may: its body
        // is checked against a hole, its self reference against `?F x₁ … xₙ`.
        let omitted = if binding.recursive && binding.annotation.is_none() {
            let omitted = self.omitted_result_type(&parameters)?;
            self.omitted_results.push(omitted.clone());
            Some(omitted)
        } else {
            None
        };
        // Signatures see the enclosing scope. Nonrecursive values do too;
        // recursive values introduce their self binder after this phase.
        Ok(Build {
            value_syntax: binding.value,
            binding,
            expected,
            result_type: None,
            written_result_type: None,
            checkpoint: None,
            lift_name,
            outer_parent,
            outer_local_self,
            parameters,
            header_parameters,
            lambdas: Vec::new(),
            saved,
            outer_recursion: None,
            marker: None,
            partial,
            matched_columns: Vec::new(),
            generalized_parameters: HashSet::new(),
            course_parameter: None,
            well_founded: false,
            executable: None,
            precomputed_obligation: None,
            omitted,
            lambdas_opened: false,
            replaying_continuation: false,
        })
    }

    /// A recursive local's written lambdas belong to its function telescope,
    /// just like named header parameters. Check their domains with the local
    /// self in scope, so an outer declaration with the same name cannot supply
    /// an annotation that the source's actual recursive name would invalidate.
    pub(super) fn open_local_recursive_lambdas<'a>(
        &mut self,
        build: &mut Build<'a>,
    ) -> Result<(), NatDefinitionElabError> {
        if build.lambdas_opened {
            return Ok(());
        }
        build.lambdas_opened = true;
        let syntax = prepared(self, build.value_syntax)?;
        if self.lambda_syntax(syntax)?.is_none() {
            return Ok(());
        }
        let saved = self.txn.lctx.clone();
        let outer = self.recursion.clone();
        let enclosing = self.enclosing_recursions.len();
        let parent = self.local_function_lifting.parent.clone();
        let local_self = self.local_function_lifting.active_local_self.clone();
        self.start_local_function_value(build, None)?;
        let marker = build
            .marker
            .clone()
            .expect("temporary local recursive self");
        let (body, expected, mut lambdas) = self.open_recursive_lambdas(
            build.value_syntax,
            build.result_type.clone(),
            &mut build.parameters,
            Some(&marker),
        )?;
        let expected = expected.ok_or_else(|| failure(SourceInferenceError::ExpectedFunction))?;
        // A recursive call in a domain precedes the structural match, so no
        // smaller constructor field can justify it. Do not retain a temporary
        // self through the domains or turn it into an ordinary captured value.
        for parameter in &build.parameters[build.header_parameters..] {
            if self.elimination_reads(&parameter.type_)?.contains(&marker) {
                return Err(failure(SourceInferenceError::Recursion(
                    recursion::RecursionError::NotDecreasing,
                )));
            }
        }
        if self.elimination_reads(&expected)?.contains(&marker) {
            return Err(failure(SourceInferenceError::Recursion(
                recursion::RecursionError::NotDecreasing,
            )));
        }
        for lambda in &mut lambdas {
            self.forget_telescope_local(lambda, &marker)?;
        }
        self.txn.lctx = saved;
        for parameter in &build.parameters[build.header_parameters..] {
            self.tick()?;
            tactics::eliminate::add_local(&mut self.txn.lctx, parameter);
        }
        self.recursion = outer;
        self.enclosing_recursions.truncate(enclosing);
        self.local_function_lifting.parent = parent;
        self.local_function_lifting.active_local_self = local_self;
        build.marker = None;
        build.outer_recursion = None;
        build.written_result_type = build.result_type.clone();
        build.value_syntax = body;
        build.result_type = Some(expected.clone());
        build.lambdas = lambdas;
        // When `let rec` omitted its result annotation and opened lambda/equation
        // parameters (`where go | [], as => ...`), refresh `omitted` over the full
        // telescope so recursive motives abstract those parameters instead of
        // referencing a hole whose lctx contains them.
        if build.parameters.len() > build.header_parameters
            && let Some(old_omitted) = build.omitted.take()
        {
            self.settle_omitted_result(&old_omitted)?;
            let new_omitted = self.omitted_result_type(&build.parameters)?;
            self.constrain(&expected, &new_omitted.body)?;
            self.omitted_results.push(new_omitted.clone());
            build.result_type = Some(new_omitted.body.clone());
            build.omitted = Some(new_omitted);
        }
        Ok(())
    }

    /// Suspend a recursive local whose parameter types still contain metavariables
    /// so its continuation can constrain them from call sites before body
    /// elaboration and structural/course-of-values candidate selection run.
    pub(super) fn suspend_recursive_local_function<'a>(
        &mut self,
        mut build: Build<'a>,
    ) -> Result<(RecursiveReplay<'a>, Typed), NatDefinitionElabError> {
        for index in 0..build.parameters.len() {
            self.tick()?;
            let domain = self.instantiate(&build.parameters[index].type_)?;
            let sort = self
                .known_type(&domain)?
                .ok_or_else(|| failure(SourceInferenceError::ExpectedType))?;
            let mut domain = Typed {
                value: domain,
                type_: sort,
            };
            self.capture_bound_metavars(&build.parameters, &build.saved, &mut domain)?;
            build.parameters[index].type_ = domain.value;
        }
        let result_raw = build
            .result_type
            .clone()
            .expect("recursive local result type");
        let result = self.instantiate(&result_raw)?;
        let sort = self
            .known_type(&result)?
            .ok_or_else(|| failure(SourceInferenceError::ExpectedType))?;
        let mut signature = Typed {
            value: result,
            type_: sort,
        };
        self.capture_bound_metavars(&build.parameters, &build.saved, &mut signature)?;
        if build.omitted.is_none() {
            build.result_type = Some(signature.value.clone());
        }
        // Calls against the placeholder must see the written argument names,
        // just like calls against the completed helper.
        let (header, lambdas) = build.parameters.split_at(build.header_parameters);
        let mut type_ = self.forall_captured(lambdas, signature.value)?;
        if let Some(written) = &build.written_result_type {
            type_ = self.local_function_header_type(written, &type_)?;
        }
        let type_ = self.forall_captured(header, type_)?;
        self.txn.lctx = build.saved.clone();
        let name = self.fresh_name()?;
        let placeholder = MVarId(name.clone());
        self.txn.mvars.declare(
            placeholder.clone(),
            name,
            type_.clone(),
            self.txn.lctx.clone(),
            MetavarKind::SyntheticOpaque,
            0,
            None,
        );
        let value = Typed {
            value: Expr::mvar(placeholder.clone()),
            type_: type_.clone(),
        };
        Ok((
            RecursiveReplay {
                build,
                placeholder,
                type_,
            },
            value,
        ))
    }

    /// Restore the local context and instantiated parameter/result types of a
    /// suspended recursive local so structural/course candidates see concrete
    /// inductive families learned from the continuation.
    pub(super) fn begin_recursive_local_replay<'a>(
        &mut self,
        mut build: Build<'a>,
    ) -> Result<Build<'a>, NatDefinitionElabError> {
        self.flush(false)?;
        self.txn.lctx = build.saved.clone();
        for parameter in &mut build.parameters {
            self.tick()?;
            parameter.type_ = self.instantiate(&parameter.type_)?;
            tactics::eliminate::add_local(&mut self.txn.lctx, parameter);
        }
        if let Some(omitted) = build.omitted.take() {
            let instantiated = self.instantiate(&omitted.body)?;
            if !instantiated.has_expr_mvar() {
                self.settle_omitted_result(&omitted)?;
                build.result_type = Some(instantiated);
            } else {
                build.result_type = Some(omitted.body.clone());
                build.omitted = Some(omitted);
            }
        } else if let Some(result_type) = &mut build.result_type {
            *result_type = self.instantiate(result_type)?;
        }
        build.replaying_continuation = true;
        Ok(build)
    }

    pub(super) fn finish_recursive_local_replay(
        &mut self,
        placeholder: MVarId,
        expected_type: &Expr,
        value: Typed,
        mut continuation: Typed,
    ) -> Result<Typed, NatDefinitionElabError> {
        self.constrain_type(&value.type_, expected_type)?;
        self.txn
            .assign_mvar(
                placeholder,
                value.value,
                AssignmentJustification::SyntheticHole,
            )
            .map_err(|error| {
                failure(SourceInferenceError::Unification(Box::new(
                    UnificationError::Metavariable(error),
                )))
            })?;
        self.flush(false)?;
        continuation.value = self.instantiate(&continuation.value)?;
        continuation.type_ = self.instantiate(&continuation.type_)?;
        Ok(continuation)
    }

    pub(super) fn start_local_function_value(
        &mut self,
        build: &mut Build<'_>,
        column: Option<usize>,
    ) -> Result<(), NatDefinitionElabError> {
        if !build.binding.recursive {
            return Ok(());
        }
        self.local_function_lifting.parent = build.lift_name.clone();
        // The function is not in scope in its signature. Only now can its
        // complete type and private recursive marker be introduced.
        build.outer_recursion = self.recursion.take();
        if let Some(outer) = &build.outer_recursion {
            self.enclosing_recursions.push(outer.clone());
        }
        let expected = build
            .result_type
            .as_ref()
            .expect("recursive result annotation");
        let mut body = original(self, build.value_syntax)?;
        while let Some(inner) = parenthesized_inner(body)? {
            self.tick()?;
            body = inner;
        }
        let marker = if let Some(decreasing) = build.course_parameter {
            if let Some(recursion::TerminationHint::Structural(hint)) = &build.binding.termination
                && self.structural_hint_parameter(
                    hint,
                    &build.parameters,
                    build.header_parameters,
                )? != decreasing
            {
                return Err(failure(SourceInferenceError::Recursion(
                    recursion::RecursionError::NotDecreasing,
                )));
            }
            // Like a top-level course candidate, retain the other matched
            // parameters when building the motive. Otherwise a call on two
            // tails first treats the second list as fixed and replays the
            // whole source body to generalize it. Keep using the ordinary
            // decision tree below, not a primitive candidate's column split.
            if let Some(&(root, _)) = build
                .matched_columns
                .iter()
                .find(|&&(_, position)| position == decreasing)
            {
                let matched: Vec<_> = build.matched_columns.iter().map(|&(_, pos)| pos).collect();
                self.prepare_recursion(
                    &build.binding.name,
                    &build.parameters,
                    body,
                    Some(expected),
                    root,
                    &matched,
                )?;
            } else {
                self.prepare_recursion_parameter(
                    &build.binding.name,
                    &build.parameters,
                    expected,
                    decreasing,
                )?;
            }
            let recursion = self.recursion.as_mut().expect("local course candidate");
            recursion.generalized_parameters = build.generalized_parameters.clone();
            // First check the original body with only its abstract self. The
            // driver's next phase installs the checked induction dictionary.
            recursion.pending = false;
            recursion.reference.clone()
        } else if let Some(column) = column {
            let columns = &build.matched_columns;
            if let Some(recursion::TerminationHint::Structural(hint)) = &build.binding.termination {
                let parameter = self.structural_hint_parameter(
                    hint,
                    &build.parameters,
                    build.header_parameters,
                )?;
                if !columns
                    .iter()
                    .any(|&(candidate, position)| candidate == column && position == parameter)
                {
                    // The initial nonrecursive candidate still runs first.
                    // A surviving self reference may try only the column the
                    // hint selects, never silently succeed on another one.
                    return Err(failure(SourceInferenceError::Recursion(
                        recursion::RecursionError::NotDecreasing,
                    )));
                }
            }
            let matched: Vec<_> = columns.iter().map(|(_, position)| *position).collect();
            self.prepare_recursion(
                &build.binding.name,
                &build.parameters,
                body,
                Some(expected),
                column,
                &matched,
            )?;
            self.recursion
                .as_mut()
                .expect("local structural candidate")
                .generalized_parameters = build.generalized_parameters.clone();
            self.recursion
                .as_ref()
                .expect("local structural candidate")
                .reference
                .clone()
        } else {
            // `let rec` is also legal without a recursive occurrence. An
            // unsupported recursive occurrence keeps this marker and fails
            // the complete-term escape check below, including unused values.
            let reference = self.reference_result(expected);
            let mut type_ = self.instantiate(&reference)?;
            for parameter in build.parameters.iter().rev() {
                self.tick()?;
                type_ = Expr::forall_e(
                    self.declared_binder_name(parameter),
                    self.instantiate(&parameter.type_)?,
                    type_
                        .abstract_fvar(&parameter.id, 0)
                        .map_err(|_| failure(SourceInferenceError::Scope))?,
                    parameter.binder_info,
                );
            }
            Typed {
                value: Expr::fvar(FVarId(self.fresh_name()?)),
                type_,
            }
        };
        if let Syntax::Node { kind, args, .. } = prepared(self, build.value_syntax)?
            && kind == &parser_kind(&["Term", "localRecValue"])
        {
            let index = column.map_or(1, |column| column + 2);
            build.value_syntax = args
                .get(index)
                .ok_or_else(|| failure(SourceInferenceError::Scope))?;
            if build.value_syntax.is_missing() {
                return Err(failure(SourceInferenceError::Recursion(
                    recursion::RecursionError::RootMatchRequired,
                )));
            }
            if let Some(recursion) = &mut self.recursion {
                recursion.matrix = true;
            }
        }
        let ExprNode::FVar { id } = marker.value.node() else {
            return Err(failure(SourceInferenceError::Scope));
        };
        self.remember_trace_auxiliary(id);
        build.marker = Some(id.clone());
        if build.partial && build.checkpoint.is_some() {
            self.register_partial_local(
                build
                    .lift_name
                    .as_ref()
                    .ok_or_else(|| failure(SourceInferenceError::Scope))?,
                id,
            )?;
        }
        // Put the self binder BEFORE the parameters: self shadows an outer
        // local/global, but a parameter with the same source name shadows self.
        let mut context = LocalContext::new();
        for local in build.saved.decls() {
            self.tick()?;
            let mut local = local.clone();
            // A top-level recursive marker normally resolves through the
            // active Recursion record. That record is suspended while this
            // local function is checked. Retain the same identity at its same
            // lexical position, under its fully qualified source name, so the
            // enclosing recursor can still validate and lower every call.
            // Local recursive names already have the appropriate binding.
            if local.user_name.is_anonymous()
                && let Some(outer) = &build.outer_recursion
                && local.id == outer.marker
            {
                local.user_name = outer.name.clone();
            }
            tactics::eliminate::add_local(&mut context, &local);
        }
        context.add_param(
            id.clone(),
            build.binding.name.clone(),
            marker.type_,
            BinderInfo::Default,
        );
        for parameter in &build.parameters {
            self.tick()?;
            tactics::eliminate::add_local(&mut context, parameter);
        }
        self.txn.lctx = context;
        // Only the first ordinary candidate has a provisional self whose
        // eventual absence can prove that no recursion lowering is needed.
        // Selected structural/course and partial candidates retain their
        // existing recursive-call and closure obligations.
        self.local_function_lifting.active_local_self =
            (!build.partial && column.is_none() && build.course_parameter.is_none())
                .then(|| id.clone());
        Ok(())
    }

    pub(super) fn close_local_function(
        &mut self,
        build: &Build<'_>,
        mut value: Typed,
    ) -> Result<Typed, NatDefinitionElabError> {
        self.flush(false)?;
        value.value = self.instantiate(&value.value)?;
        value.type_ = self.instantiate(build.result_type.as_ref().unwrap_or(&value.type_))?;
        if let Some(marker) = &build.marker
            && ((!build.partial && self.elimination_reads(&value.value)?.contains(marker))
                || self.elimination_reads(&value.type_)?.contains(marker))
        {
            if let Some(name) = &build.lift_name {
                self.ensure_induction_names_available(std::slice::from_ref(name))?;
            }
            return Err(failure(SourceInferenceError::Recursion(
                recursion::RecursionError::NotDecreasing,
            )));
        }
        value = self.close_recursive_lambdas(&build.lambdas, value)?;
        if let Some(written) = &build.written_result_type {
            value.type_ = self.local_function_header_type(written, &value.type_)?;
        }
        // Header parameters close here rather than through finish_telescope.
        // Goals solved by the continuation must keep their local dictionaries
        // and inferred domains underneath these binders.
        value.value = self.instantiate(&value.value)?;
        value.type_ = self.instantiate(&value.type_)?;
        let parameters = &build.parameters[..build.header_parameters];
        self.capture_bound_metavars(parameters, &build.saved, &mut value)?;
        if self.capture_bound_coercions(parameters, &build.saved, &value)? {
            value.value = self.instantiate(&value.value)?;
            value.type_ = self.instantiate(&value.type_)?;
        }
        for local in parameters.iter().rev() {
            self.tick()?;
            let domain = self.instantiate(&local.type_)?;
            let value_domain = if build.binding.recursive {
                domain.clone()
            } else {
                operators::cleanup_annotations(domain.clone())
            };
            value.value = value
                .value
                .abstract_fvar(&local.id, 0)
                .map_err(|_| failure(SourceInferenceError::Scope))?;
            value.type_ = value
                .type_
                .abstract_fvar(&local.id, 0)
                .map_err(|_| failure(SourceInferenceError::Scope))?;
            value.value = Expr::lam(
                local.user_name.clone(),
                value_domain,
                value.value,
                local.binder_info,
            );
            value.type_ = Expr::forall_e(
                local.user_name.clone(),
                domain,
                value.type_,
                local.binder_info,
            );
        }
        self.txn.lctx = build.saved.clone();
        if build.binding.recursive {
            self.local_function_lifting.parent = build.outer_parent.clone();
            self.local_function_lifting.active_local_self = build.outer_local_self.clone();
            self.recursion = build.outer_recursion.clone();
            if build.outer_recursion.is_some() {
                self.enclosing_recursions.pop();
            }
        }
        // An explicit result remains in the let-bound function's full type.
        // K1 therefore checks it even when the enclosing body never calls f.
        Ok(value)
    }

    /// Closing the actual lambdas supplies a function telescope even while a
    /// header hole's universe constraints await the continuation's arguments.
    /// Keep the written prefix's names, domains and implicitness, but expose a
    /// known inferred Pi at an assignable type-hole tail. The original header
    /// equations from `finish_telescope` remain obligations; this inspection
    /// makes no assignments and cannot disclose an opaque local type.
    fn local_function_header_type(
        &mut self,
        written: &Expr,
        inferred: &Expr,
    ) -> Result<Expr, NatDefinitionElabError> {
        let written = self.instantiate(written)?;
        let saved = self.txn.lctx.clone();
        let result = (|| {
            let mut declared = written.clone();
            let mut inferred = inferred.clone();
            let mut prefix = Vec::new();
            loop {
                self.tick()?;
                let actual = self.whnf(&inferred)?;
                let ExprNode::ForallE {
                    body: actual_body, ..
                } = actual.node()
                else {
                    return Ok(written.clone());
                };
                let formal = self.whnf(&declared)?;
                if let ExprNode::ForallE {
                    binder_name,
                    binder_type,
                    body,
                    binder_info,
                } = formal.node()
                {
                    // Open both telescopes at the same fresh local. Reduction
                    // must never inspect their dependent bodies as loose terms.
                    let id = FVarId(self.fresh_name()?);
                    self.txn.lctx.add_param(
                        id.clone(),
                        binder_name.clone(),
                        binder_type.clone(),
                        *binder_info,
                    );
                    prefix.push((
                        id.clone(),
                        binder_name.clone(),
                        binder_type.clone(),
                        *binder_info,
                    ));
                    let local = Expr::fvar(id);
                    declared = self.substitute(body, &local)?;
                    inferred = self.substitute(actual_body, &local)?;
                    continue;
                }
                let mut head = &formal;
                while let ExprNode::App { f, .. } = head.node() {
                    self.tick()?;
                    head = f;
                }
                let ExprNode::MVar { id } = head.node() else {
                    return Ok(written.clone());
                };
                if !self.txn.mvars.assignment_permitted(id)
                    || self.txn.mvars.is_assigned(id)
                    || !self.txn.mvars.get_decl(id).is_some_and(|declaration| {
                        declaration.kind == MetavarKind::Natural && declaration.delayed.is_none()
                    })
                {
                    return Ok(written.clone());
                }
                let mut type_ = actual;
                for (id, name, domain, style) in prefix.into_iter().rev() {
                    self.tick()?;
                    type_ = Expr::forall_e(
                        name,
                        domain,
                        type_
                            .abstract_fvar(&id, 0)
                            .map_err(|_| failure(SourceInferenceError::Scope))?,
                        style,
                    );
                }
                return Ok(type_);
            }
        })();
        self.txn.lctx = saved;
        result
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn candidate_restore_preserves_spent_work_but_no_speculative_state() {
        let mut context = Context::new(&Environment::new(), Budget::DEFAULT);
        let missing = Syntax::Missing;
        let binding = Binding {
            name: Name::from_components(["go"]),
            identifier: &missing,
            opaque: false,
            recursive: true,
            parameters: &missing,
            annotation: Some(&missing),
            value: &missing,
            body: &missing,
            termination: None,
            attributes: scope::simp::LocalAttributes::default(),
        };
        let build = Build {
            binding,
            expected: None,
            result_type: None,
            written_result_type: None,
            value_syntax: &missing,
            checkpoint: None,
            lift_name: None,
            outer_parent: None,
            outer_local_self: None,
            parameters: Vec::new(),
            header_parameters: 0,
            lambdas: Vec::new(),
            saved: LocalContext::new(),
            outer_recursion: None,
            marker: None,
            partial: false,
            matched_columns: Vec::new(),
            generalized_parameters: HashSet::new(),
            course_parameter: None,
            well_founded: false,
            executable: None,
            precomputed_obligation: None,
            omitted: None,
            lambdas_opened: false,
            replaying_continuation: false,
        };
        let checkpoint = Checkpoint::new(&mut context, build, 3, 7).unwrap();
        let initial_next = context.next;
        let initial_mvars = context.txn.mvars.clone();
        let hole = context.hole(Expr::sort(Level::zero())).unwrap();
        context
            .equations
            .push(SourceEquation::inference(hole.clone(), hole));
        context.attempt_depth = 12;
        context.local_function_lifting.active_local_self =
            Some(FVarId(Name::from_components(["speculativeSelf"])));
        let spent = context.txn.budget.heartbeats_consumed;
        assert!(spent > checkpoint.context.txn.budget.heartbeats_consumed);
        checkpoint.restore(&mut context);
        assert_eq!(context.txn.budget.heartbeats_consumed, spent);
        assert_eq!(context.next, initial_next);
        assert_eq!(context.txn.mvars, initial_mvars);
        assert_eq!(context.attempt_depth, 0);
        assert!(context.local_function_lifting.active_local_self.is_none());
        assert!(context.equations.is_empty());
        context.txn.budget.max_heartbeats = spent;
        assert!(matches!(
            context.tick(),
            Err(NatDefinitionElabError::Inference(
                SourceInferenceError::ResourceLimit
            ))
        ));
    }

    #[test]
    fn prepared_local_matrices_do_not_rewrite_their_original_candidates() {
        let source = b"def result : Nat := let rec go (a b : Nat) : Nat := match a, b with | _, .zero => a | _, .succ k => go a k; go 0 3";
        let parsed = fln_parse::parse_definition(source).unwrap();
        let mut context = Context::new(&Environment::new(), Budget::DEFAULT);
        let once = context
            .lower_pattern_matrices(parsed.syntax())
            .unwrap()
            .into_owned();
        let next = context.next;
        let twice = context.lower_pattern_matrices(&once).unwrap();
        assert_eq!(*twice, once);
        assert_eq!(context.next, next);
    }
}
