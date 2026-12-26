//! Raw tactic traces are observational data, never proof authority.
//!
//! The pin's Term.SavedState.restore retains raw traces across backtracking.
//! A command-local shared log mirrors that rule without process-global state.
use super::*;

pub(crate) fn abstract_nested_proofs_in_elaborated(
    elaborated: &mut ElaboratedDeclaration,
    base_env: &Environment,
    generated_name_env: Option<&Environment>,
    private_auxiliaries: bool,
    kernel: Budget,
    scope: &SourceScope,
) -> Result<(), NatDefinitionElabError> {
    super::tactics::auxiliary::abstract_nested_proofs_in_elaborated(
        elaborated,
        base_env,
        generated_name_env,
        private_auxiliaries,
        kernel,
        scope,
    )
}
use std::{
    collections::{HashMap, HashSet},
    sync::{Arc, Mutex},
};

/// The metadata key of a conv goal's target in a trace (`mkLHSGoalRaw e = mkAnnotation
/// `_lhsGoal e`, vendored src/Lean/Elab/Tactic/Conv/Basic.lean): a display shows the goal's
/// left-hand side, as `| lhs`.
pub const LHS_GOAL_KEY: &str = "_lhsGoal";
const MAX_EVENTS: usize = 4096;
const MAX_GOALS: usize = 256;
const MAX_LOCALS: usize = 4096;
const MAX_MESSAGE_BYTES: usize = 16 * 1024 * 1024;

#[derive(Clone)]
pub(super) struct PatternCase {
    pub(super) after: Option<FVarId>,
    pub(super) original: FVarId,
    pub(super) user_name: Name,
    pub(super) type_: Expr,
    pub(super) binder_info: BinderInfo,
    pub(super) inputs: HashSet<FVarId>,
    pub(super) reintroduced: Vec<(FVarId, FVarId)>,
    pub(super) display: Option<PatternCaseDisplay>,
}

#[derive(Clone)]
pub(super) struct PatternCaseDisplay {
    target: (Expr, Expr),
    types: HashMap<FVarId, Expr>,
}

#[derive(Debug, Clone, PartialEq)]
pub struct TraceGoal {
    pub tag: Name,
    pub target: Expr,
    pub locals: LocalContext,
    /// Keep auxiliary locals in scope for the target and later hypotheses.
    /// The goal display omits their own rows.
    pub auxiliary_locals: HashSet<FVarId>,
}

/// Origin of a traced `simp` rule (`Lean/Meta/Tactic/Simp/SimpTheorems.lean:258-268`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SimpTraceOrigin {
    Decl { name: Name, post: bool, inv: bool },
    Local { id: FVarId, inv: bool },
}

/// Outcome of `discharge?'` (`Lean/Meta/Tactic/Simp/Rewrite.lean:21-26`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SimpDischargeOutcome {
    Proved,
    NotProved,
    MaxDepth,
}

/// One structured `Meta.Tactic.simp.{rewrite,discharge}` trace tree node.
#[derive(Debug, Clone, PartialEq)]
pub enum SimpTraceEvent {
    /// `[Meta.Tactic.simp.rewrite] <ppSimpTheorem>:<indentExpr lhs>\n==><indentExpr rhs>`
    Rewrite {
        origin: SimpTraceOrigin,
        priority: u32,
        perm: bool,
        lhs: Expr,
        rhs: Expr,
    },
    /// `[Meta.Tactic.simp.rewrite] <ppSimpTheorem>, perm rejected <lhs> ==> <rhs>`
    PermRejected {
        origin: SimpTraceOrigin,
        priority: u32,
        lhs: Expr,
        rhs: Expr,
    },
    /// `[Meta.Tactic.simp.rewrite] unfold <const>, <lhs> ==> <rhs>`
    Unfold {
        constant: Name,
        lhs: Expr,
        rhs: Expr,
    },
    /// `[Meta.Tactic.simp.discharge] ✅️ <ppOrigin> discharge <✅️|❌️[ max depth]><indentExpr goal>`
    /// with nested child traces indented beneath it.
    Discharge {
        origin: SimpTraceOrigin,
        goal: Expr,
        outcome: SimpDischargeOutcome,
        children: Vec<SimpTraceEvent>,
    },
}

/// Structured trace events emitted by a single `simp`/`simp_all`/`dsimp` call.
#[derive(Debug, Clone, PartialEq)]
pub struct SimpTraceBlock {
    pub locals: LocalContext,
    pub events: Vec<SimpTraceEvent>,
}

fn simp_trace_event_count(events: &[SimpTraceEvent]) -> usize {
    let mut count = 0usize;
    let mut stack: Vec<&SimpTraceEvent> = events.iter().collect();
    while let Some(event) = stack.pop() {
        count = count.saturating_add(1);
        if let SimpTraceEvent::Discharge { children, .. } = event {
            stack.extend(children.iter());
        }
    }
    count
}

#[derive(Debug, Clone, PartialEq)]
pub enum TraceContent {
    Goals(Vec<TraceGoal>),
    Message(String),
    /// An information message (`logInfoAt`), such as `simp?`'s `Try this:` suggestion. Unlike a
    /// raw trace it is part of the elaboration state, so a failed alternative discards it
    /// (`Core.SavedState.restore` restores the message log, `Term.SavedState.restore` keeps
    /// only the trace state), and the pin logs it before the command's traces.
    Info(String),
    /// Structured `Meta.Tactic.simp.{rewrite,discharge}` trace tree emitted by one simp call.
    SimpTrace(SimpTraceBlock),
}

#[derive(Debug, Clone, PartialEq)]
pub struct SourceTrace {
    /// Syntax byte offset relative to its command. Elaboration returns a
    /// normalized offset; the source engine maps it to the original buffer.
    pub at: usize,
    pub content: TraceContent,
    pub scope: SourceScope,
}

/// Observations accompany an untrusted candidate, never replace its checks.
pub struct ObservedDeclaration {
    pub candidate: ElaboratedDeclaration,
    pub traces: Vec<SourceTrace>,
}

/// An `example`, what has to be admitted before it, and what its tactics showed.
pub struct ObservedExample {
    pub declaration: Declaration,
    pub auxiliary_declarations: Vec<Declaration>,
    pub traces: Vec<SourceTrace>,
}

/// The ordinary scoped definition elaborator with an explicit diagnostic owner.
/// Entry points returning only a declaration retain their refusal when a raw
/// trace is actually executed, rather than silently dropping its output.
pub fn elaborate_definition(
    syntax: &Syntax,
    environment: &Environment,
    kernel: Budget,
    scope: &SourceScope,
) -> Result<ObservedDeclaration, NatDefinitionElabError> {
    let scope = scope.for_declaration(syntax)?;
    let mut context = Context::scoped(environment, kernel, &scope)?;
    context.traces.enable();
    context.allow_auxiliary_declarations = true;
    context.allow_inline_matchers =
        !(context.source_scope.exports_declaration() && !context.source_scope.expose_definitions);
    context.native = scope.native.clone();
    let declaration = definition_in_context(syntax, &mut context)?;
    let local_functions = context.lift_local_functions(&declaration)?;
    let local_function_reducibilities = context.take_local_function_reducibilities();
    let local_function_equations = context.take_local_function_equation_infos();
    let traces = context.observations()?;
    let (matchers, compiled_value, compiled_sunfold) = context.take_matcher_effects();
    let mut candidate = ElaboratedDeclaration {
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
    };
    abstract_nested_proofs_in_elaborated(
        &mut candidate,
        environment,
        None,
        context.private_auxiliary_declarations,
        kernel,
        &scope,
    )?;
    Ok(ObservedDeclaration { candidate, traces })
}

/// Examples share definition elaboration but their successor remains scratch-only.
pub fn elaborate_example(
    syntax: &Syntax,
    name: Name,
    environment: &Environment,
    kernel: Budget,
    scope: &SourceScope,
) -> Result<(Declaration, Vec<SourceTrace>), NatDefinitionElabError> {
    let mut context = Context::scoped(environment, kernel, scope)?;
    context.traces.enable();
    let declaration = scope::example_in_context(syntax, name, &mut context)?;
    let traces = context.observations()?;
    Ok((declaration, traces))
}

/// [`elaborate_example`] with ordered auxiliary declarations and native evaluation
/// enabled, matching [`scope::elaborate_example_with_auxiliaries`]. The environment is the one the
/// traces speak of: it has the matchers of the example, which nothing outside will see.
pub fn elaborate_example_with_auxiliaries(
    syntax: &Syntax,
    name: Name,
    environment: &Environment,
    kernel: Budget,
    scope: &SourceScope,
) -> Result<(ObservedExample, Environment), NatDefinitionElabError> {
    let mut context = Context::scoped(environment, kernel, scope)?;
    context.native = scope.native.clone();
    context.allow_auxiliary_declarations = true;
    context.allow_inline_matchers = true;
    context.inline_matcher_as_auxiliary = true;
    context.traces.enable();
    let declaration = scope::example_in_context(syntax, name, &mut context)?;
    let traces = context.observations()?;
    Ok((
        ObservedExample {
            declaration,
            auxiliary_declarations: std::mem::take(&mut context.auxiliary_declarations),
            traces,
        },
        context.txn.env,
    ))
}

#[derive(Clone, Default)]
pub(super) struct TraceLog(Option<Arc<Mutex<RetainedTraces>>>);

#[derive(Default)]
struct RetainedTraces {
    events: Vec<SourceTrace>,
    units: usize,
    message_bytes: usize,
}

impl TraceLog {
    pub fn enabled(&self) -> bool {
        self.0.is_some()
    }
    pub fn enable(&mut self) {
        self.0 = Some(Arc::new(Mutex::new(RetainedTraces::default())));
    }
    pub fn collect(&self) -> Result<Vec<SourceTrace>, NatDefinitionElabError> {
        self.0.as_ref().map_or_else(
            || Ok(Vec::new()),
            |log| {
                log.lock()
                    .map(|log| log.events.clone())
                    .map_err(|_| failure(SourceInferenceError::Scope))
            },
        )
    }
    fn append(&self, event: SourceTrace) -> Result<(), NatDefinitionElabError> {
        let Some(log) = &self.0 else {
            return Err(failure(SourceInferenceError::Tactic(
                tactics::TacticError::UnsupportedTactic(parser_kind(&["Tactic", "traceState"])),
            )));
        };
        let mut log = log
            .lock()
            .map_err(|_| failure(SourceInferenceError::Scope))?;
        let (incoming, bytes) = match &event.content {
            TraceContent::Goals(goals) => {
                (goals.iter().map(|g| g.locals.len() + 1).sum::<usize>(), 0)
            }
            TraceContent::Message(message) | TraceContent::Info(message) => (0, message.len()),
            TraceContent::SimpTrace(block) => (
                block
                    .locals
                    .len()
                    .saturating_add(simp_trace_event_count(&block.events)),
                0,
            ),
        };
        if log.events.len() >= MAX_EVENTS
            || incoming.saturating_add(log.units) > 65_536
            || bytes.saturating_add(log.message_bytes) > MAX_MESSAGE_BYTES
        {
            return Err(failure(SourceInferenceError::ResourceLimit));
        }
        log.units += incoming;
        log.message_bytes += bytes;
        log.events.push(event);
        Ok(())
    }
}

pub(super) fn append_tag(parent: &Name, child: &Name) -> Name {
    let mut parts = Vec::new();
    let mut current = child.clone();
    while !current.is_anonymous() {
        parts.push(current.clone());
        current = current.parent();
    }
    parts
        .into_iter()
        .rev()
        .fold(parent.clone(), |tag, part| match part.leaf_view() {
            LeafView::Str(s) => Name::str(tag, s),
            LeafView::Num(n) => Name::num(tag, n),
            LeafView::Anonymous => tag,
        })
}

impl Context {
    /// The matrix compiles numeric patterns to constructors. A tactic trace keeps the
    /// written spelling where that constructor specialized the original goal.
    pub(super) fn remember_tactic_pattern_display(
        &mut self,
        parent: &tactics::ProofGoal,
        goal: &tactics::ProofGoal,
        pattern: &Syntax,
    ) -> Result<(), NatDefinitionElabError> {
        let mut cases = goal.lctx.decls().iter().filter_map(|local| {
            self.trace_pattern_cases
                .get(&local.id)
                .map(|case| (local, case))
        });
        let (Some((local, case)), None) = (cases.next(), cases.next()) else {
            return Ok(());
        };
        let Some(value) = &local.value else {
            return Ok(());
        };
        let mut trial = self.clone();
        trial.traces = TraceLog::default();
        trial.txn.lctx = goal.lctx.clone();
        let written = trial.term_without_implicit_lambda(pattern, Some(case.type_.clone()))?;
        trial.resolve_instances_with_defaults()?;
        trial.flush(true)?;
        let spelling = trial.instantiate(&written.value)?;
        if spelling.has_expr_mvar()
            || spelling.has_level_mvar()
            || !trial.coercion_eq(&spelling, value)?
        {
            return Ok(());
        }
        let mut replacements = vec![(case.original.clone(), value.clone())];
        replacements.extend(
            case.reintroduced
                .iter()
                .map(|(old, new)| (old.clone(), Expr::fvar(new.clone()))),
        );
        let target = trial.instantiate(&goal.target)?;
        if trial.instantiate_trace_term(&parent.target, &replacements)? != target {
            return Ok(());
        }
        replacements[0].1 = spelling;
        let display_target = trial.instantiate_trace_term(&parent.target, &replacements)?;
        let mut types = HashMap::new();
        for (old, new) in &case.reintroduced {
            if let Some(original) = parent.lctx.find(old) {
                types.insert(
                    new.clone(),
                    trial.instantiate_trace_term(&original.type_, &replacements)?,
                );
            }
        }
        let id = local.id.clone();
        self.txn.budget.heartbeats_consumed = trial.txn.budget.heartbeats_consumed;
        if let Some(case) = self.trace_pattern_cases.get_mut(&id) {
            case.display = Some(PatternCaseDisplay {
                target: (target, display_target),
                types,
            });
        }
        Ok(())
    }

    /// Remember the matrix columns that are no variable of a row whose alternative shows its
    /// goal: the pin elaborates an alternative in the context of its pattern variables alone.
    pub(super) fn remember_matched_columns(
        &mut self,
        witness: &Name,
        matched: &[Name],
        body: &Syntax,
    ) {
        if self.traces.enabled() && !matched.is_empty() && contains_trace(body) {
            self.trace_matched_columns
                .entry(witness.clone())
                .or_default()
                .extend(matched.iter().cloned());
        }
    }

    /// Entering such a row, give each of those fields a private name of its own, so that the
    /// goals of this alternative leave it out while another row still shows it. The context
    /// to restore afterwards is returned; no declaration changes identity.
    pub(super) fn hide_matched_columns(
        &mut self,
        witness: &Name,
    ) -> Result<Option<LocalContext>, NatDefinitionElabError> {
        let Some(matched) = self.trace_matched_columns.get(witness) else {
            return Ok(None);
        };
        let hidden: Vec<FVarId> = self
            .txn
            .lctx
            .decls()
            .iter()
            .filter(|local| {
                local.is_param()
                    && matched.contains(&local.user_name)
                    && !self.is_matrix_input_column(&local.user_name)
            })
            .map(|local| local.id.clone())
            .collect();
        if hidden.is_empty() {
            return Ok(None);
        }
        let saved = self.txn.lctx.clone();
        for id in hidden {
            let name = self.matrix_name()?;
            self.txn
                .lctx
                .set_user_name(&id, name.clone())
                .ok_or_else(|| failure(SourceInferenceError::Scope))?;
            self.trace_hidden_columns.insert(name);
        }
        Ok(Some(saved))
    }

    /// Rewrite display terms through compiler-only lets and aliases in reverse
    /// order. Their values can only refer to earlier locals.
    fn instantiate_trace_term(
        &mut self,
        term: &Expr,
        replacements: &[(FVarId, Expr)],
    ) -> Result<Expr, NatDefinitionElabError> {
        let mut term = self.instantiate(term)?;
        if !term.has_fvar() {
            return Ok(term);
        }
        for (id, value) in replacements.iter().rev() {
            self.tick()?;
            let abstracted = term
                .abstract_fvar(id, 0)
                .map_err(|_| failure(SourceInferenceError::Scope))?;
            if abstracted.has_loose_bvar(0) {
                term = self.substitute(&abstracted, value)?;
            }
        }
        Ok(term)
    }

    /// The information messages this elaboration logged, then its raw traces: the pin logs an
    /// information message when its tactic runs and adds the traces as messages at the end of
    /// the command (`addTraceAsMessages`).
    fn observations(&self) -> Result<Vec<SourceTrace>, NatDefinitionElabError> {
        let mut observed = self.infos.clone();
        observed.extend(self.traces.collect()?);
        Ok(observed)
    }

    /// Log an information message at `at` (a syntax offset in the command), retained only if
    /// this elaboration state is: a restored alternative discards it. Refused, as a raw trace
    /// is, where the entry point reports no observations.
    pub(super) fn log_info(
        &mut self,
        at: usize,
        message: String,
    ) -> Result<(), NatDefinitionElabError> {
        if !self.traces.enabled() {
            return Err(failure(SourceInferenceError::Tactic(
                tactics::TacticError::SimpSuggestionUnsupported(
                    "an information message where this elaboration reports no observations",
                ),
            )));
        }
        if self.infos.len() >= MAX_EVENTS || message.len() > MAX_MESSAGE_BYTES {
            return Err(failure(SourceInferenceError::ResourceLimit));
        }
        let scope = (*self.source_scope).clone();
        self.infos.push(SourceTrace {
            at,
            content: TraceContent::Info(message),
            scope,
        });
        Ok(())
    }

    /// Remember the source stem for an inaccessible introduction. These names
    /// are display-only: tactic name resolution still uses the original local.
    pub(super) fn trace_introduced_name(&mut self, id: &FVarId, name: &Name, binder: &Name) {
        if name.parent() == Name::from_components(["_fln_source"]) {
            self.trace_hygienic_name(id, binder);
        }
    }

    /// `Lean.Elab.Term.elabLetRec` introduces its local with `withAuxDecl`.
    pub(super) fn remember_trace_auxiliary(&mut self, id: &FVarId) {
        if self.traces.enabled() {
            self.trace_auxiliary_locals.insert(id.clone());
        }
    }

    /// The pin cleans the opened declaration and lambda domains for body
    /// elaboration. Remember their identities for the diagnostic projection.
    pub(super) fn remember_trace_body_binders(&mut self, parameters: &[LocalDecl]) {
        if self.traces.enabled() {
            self.trace_body_binders
                .extend(parameters.iter().map(|parameter| parameter.id.clone()));
        }
    }

    /// Show a local as its binder's name made inaccessible (`n✝`, `n_ih✝`): an unnamed
    /// elimination field, as the pin names it after the minor premise's binder.
    pub(super) fn trace_hygienic_name(&mut self, id: &FVarId, binder: &Name) {
        if self.traces.enabled() {
            // An arrow's binder is already hygienic (`a✝`); the stem is the name under its
            // scopes, as the pin's `mkFreshBinderNameForTactic` reads it.
            let binder = binder.erase_macro_scopes();
            let stem = if binder.is_anonymous() {
                Name::from_components(["a"])
            } else {
                binder
            };
            // The existing printer uses the normal Name hygiene grammar, with
            // the exact generated identity as the scope (not a shared counter).
            let display = Name::num(
                Name::str(Name::str(stem, "_@"), "_hyg"),
                match id.0.leaf_view() {
                    LeafView::Num(n) => n,
                    _ => 0,
                },
            );
            self.trace_local_names.insert(id.clone(), display);
        }
    }

    /// Literal trace messages do not inspect or elaborate a goal. In particular
    /// they also run with no remaining goals and inside failed alternatives.
    pub(super) fn record_message_trace(
        &mut self,
        instruction: &Syntax,
    ) -> Result<(), NatDefinitionElabError> {
        self.require_declared_tactic(&["Lean", "Parser", "Tactic", "traceMessage"])?;
        let args = expect_node(
            instruction,
            &parser_kind(&["Tactic", "traceMessage"]),
            2,
            "trace message",
        )?;
        expect_atom(&args[0], "trace", "trace message keyword")?;
        let literal = expect_node(&args[1], &Name::from_components(["str"]), 1, "trace string")?;
        let Syntax::Atom { val: spelling, .. } = &literal[0] else {
            return Err(failure(SourceInferenceError::Tactic(
                tactics::TacticError::MalformedScript,
            )));
        };
        if spelling.len() > MAX_MESSAGE_BYTES {
            return Err(failure(SourceInferenceError::ResourceLimit));
        }
        for _ in spelling.as_bytes().chunks(1024) {
            self.tick()?;
        }
        let Literal::Str(message) = decode_string(spelling)? else {
            return Err(failure(SourceInferenceError::Tactic(
                tactics::TacticError::MalformedScript,
            )));
        };
        if self.trace_local_function_replay && self.traces.enabled() {
            return Ok(());
        }
        self.traces.append(SourceTrace {
            at: args[0].info().pos(true).map_or(0, |p| p.0),
            content: TraceContent::Message(message),
            scope: (*self.source_scope).clone(),
        })
    }

    pub(super) fn record_goal_trace(
        &mut self,
        instruction: &Syntax,
        goals: &[tactics::ProofGoal],
    ) -> Result<(), NatDefinitionElabError> {
        // `macro "trace_state" : conv => `(conv| tactic' => trace_state)` (`Init/Conv.lean`).
        let conv = instruction.kind() == Some(&parser_kind(&["Tactic", "Conv", "convTrace_state"]));
        let kind = if conv {
            self.require_declared_tactic(&["Lean", "Parser", "Tactic", "Conv", "convTrace_state"])?;
            parser_kind(&["Tactic", "Conv", "convTrace_state"])
        } else {
            self.require_declared_tactic(&["Lean", "Parser", "Tactic", "traceState"])?;
            parser_kind(&["Tactic", "traceState"])
        };
        let args = expect_node(instruction, &kind, 1, "trace_state")?;
        expect_atom(&args[0], "trace_state", "trace_state keyword")?;
        if goals.len() > MAX_GOALS {
            return Err(failure(SourceInferenceError::ResourceLimit));
        }
        if self.trace_local_function_replay && self.traces.enabled() {
            return Ok(());
        }
        let mut observed = Vec::new();
        for goal in goals {
            self.tick()?;
            if goal.lctx.len() > MAX_LOCALS {
                return Err(failure(SourceInferenceError::ResourceLimit));
            }
            let mut locals = LocalContext::new();
            let mut auxiliary_locals = HashSet::new();
            let mut field_aliases = HashMap::new();
            for local in goal.lctx.decls() {
                self.tick()?;
                if !self.trace_pattern_aliases.contains(&local.id) {
                    continue;
                }
                if let Some(ExprNode::FVar { id }) = local.value.as_ref().map(Expr::node)
                    && let Some(field) = goal.lctx.find(id)
                    && field.is_param()
                    && matches!(field.user_name.leaf_view(), LeafView::Num(_))
                {
                    // A shared field with two source aliases needs both rows.
                    // Keep its existing refusal until both names can be shown.
                    field_aliases
                        .entry(id.clone())
                        .and_modify(|alias| *alias = None)
                        .or_insert(Some(local));
                }
            }
            // A displayed dependent hypothesis can mention the pattern's source alias
            // even when the matrix introduced that alias after the hypothesis. Its field
            // is already in scope. Resolve the exact collapsed aliases before rendering.
            let mut replacements: Vec<_> = field_aliases
                .values()
                .flatten()
                .filter_map(|local| {
                    local
                        .value
                        .as_ref()
                        .map(|value| (local.id.clone(), value.clone()))
                })
                .collect();
            replacements.sort_by(|(left, _), (right, _)| left.0.cmp(&right.0));
            let mut ordered: Vec<_> = goal.lctx.decls().iter().collect();
            let mut source_cases = ordered.iter().filter_map(|local| {
                self.trace_pattern_cases
                    .get(&local.id)
                    .map(|case| (*local, case))
            });
            let source_case = match (source_cases.next(), source_cases.next()) {
                (Some((local, case)), None)
                    if case.display.is_some()
                        && case.after.as_ref().is_none_or(|id| goal.lctx.contains(id)) =>
                {
                    let local = ordered.remove(local.index);
                    let before = case
                        .after
                        .as_ref()
                        .and_then(|id| ordered.iter().position(|anchor| anchor.id == *id))
                        .map_or(0, |index| index + 1);
                    ordered.insert(before, local);
                    Some((local, case.clone()))
                }
                _ => None,
            };
            for local in ordered {
                self.tick()?;
                if self.is_matrix_hypothesis(local)
                    || self.trace_hidden_columns.contains(&local.user_name)
                {
                    continue;
                }
                if let Some((major, case)) = &source_case {
                    if local.id == major.id {
                        let type_ = self.instantiate_trace_term(&case.type_, &replacements)?;
                        locals.add_param(
                            local.id.clone(),
                            case.user_name.clone(),
                            type_,
                            case.binder_info,
                        );
                        continue;
                    }
                    if case.inputs.contains(&local.id)
                        && let Some(value) = &local.value
                    {
                        replacements.push((local.id.clone(), value.clone()));
                        continue;
                    }
                }
                if let Some(value) = &local.value {
                    if self.trace_pattern_inputs.contains(&local.user_name)
                        && let ExprNode::FVar { id } = value.node()
                        && goal.lctx.find(id).is_some_and(LocalDecl::is_param)
                    {
                        replacements.push((local.id.clone(), value.clone()));
                        continue;
                    }
                    if let ExprNode::FVar { id } = value.node()
                        && field_aliases
                            .get(id)
                            .and_then(|alias| *alias)
                            .is_some_and(|alias| alias.id == local.id)
                    {
                        continue;
                    }
                }
                if self.trace_auxiliary_locals.contains(&local.id) {
                    auxiliary_locals.insert(local.id.clone());
                }
                let user_name = if let Some(Some(alias)) = field_aliases.get(&local.id) {
                    alias.user_name.clone()
                } else {
                    self.trace_local_names
                        .get(&local.id)
                        .unwrap_or(&local.user_name)
                        .clone()
                };
                let type_ = source_case
                    .as_ref()
                    .and_then(|(_, case)| case.display.as_ref())
                    .and_then(|display| display.types.get(&local.id))
                    .unwrap_or(&local.type_);
                let type_ = self.instantiate_trace_term(type_, &replacements)?;
                let type_ = if self.trace_body_binders.contains(&local.id) {
                    operators::cleanup_annotations(type_)
                } else {
                    type_
                };
                if let Some(value) = &local.value {
                    let value = self.instantiate_trace_term(value, &replacements)?;
                    locals.add_let(local.id.clone(), user_name, type_, value);
                } else {
                    locals.add_param(local.id.clone(), user_name, type_, local.binder_info);
                }
            }
            let target = self.instantiate(&goal.target)?;
            let target = source_case
                .as_ref()
                .and_then(|(_, case)| case.display.as_ref())
                .filter(|display| display.target.0 == target)
                .map_or(&target, |display| &display.target.1);
            let mut target = self.instantiate_trace_term(target, &replacements)?;
            if self.conv_goals.contains(&goal.id) {
                // The pin's conv goal annotation (`mkLHSGoalRaw`): a display shows `| lhs`.
                target = Expr::mdata(
                    KVMap::from_entries(vec![(
                        Name::from_components([LHS_GOAL_KEY]),
                        fln_core::options::DataValue::OfBool(true),
                    )]),
                    target,
                );
            }
            observed.push(TraceGoal {
                tag: self
                    .goal_tags
                    .get(&goal.id)
                    .cloned()
                    .unwrap_or_else(Name::anonymous),
                target,
                locals,
                auxiliary_locals,
            });
        }
        // The goals print under the options in force at the trace, a `set_option … in` around
        // the tactic included: they decide how the pin's `ppGoal` prints them.
        let mut scope = (*self.source_scope).clone();
        scope.options = self.txn.options.clone();
        self.traces.append(SourceTrace {
            at: args[0].info().pos(true).map_or(0, |p| p.0),
            content: TraceContent::Goals(observed),
            scope,
        })
    }

    /// Record structured `Meta.Tactic.simp.{rewrite,discharge}` traces from one simp call.
    /// Empty blocks emit nothing; non-empty blocks fail closed if no trace channel is attached.
    pub(super) fn record_simp_trace(
        &mut self,
        at: usize,
        mut block: SimpTraceBlock,
    ) -> Result<(), NatDefinitionElabError> {
        if block.events.is_empty() {
            return Ok(());
        }
        if self.trace_local_function_replay && self.traces.enabled() {
            return Ok(());
        }
        let mut locals = LocalContext::new();
        for local in block.locals.decls() {
            self.tick()?;
            if self.is_matrix_hypothesis(local) {
                continue;
            }
            let user_name = self
                .trace_local_names
                .get(&local.id)
                .unwrap_or(&local.user_name)
                .clone();
            let type_ = self.instantiate(&local.type_)?;
            if let Some(value) = &local.value {
                let value = self.instantiate(value)?;
                locals.add_let(local.id.clone(), user_name, type_, value);
            } else {
                locals.add_param(local.id.clone(), user_name, type_, local.binder_info);
            }
        }
        block.locals = locals;
        let mut scope = (*self.source_scope).clone();
        scope.options = self.txn.options.clone();
        self.traces.append(SourceTrace {
            at,
            content: TraceContent::SimpTrace(block),
            scope,
        })
    }
}

/// Whether `options` currently enables any supported `trace.Meta.Tactic.simp.*` class.
pub fn options_enable_simp_trace(options: &fln_core::options::KVMap) -> bool {
    options.get_bool(
        &Name::from_components(["trace", "Meta", "Tactic", "simp", "rewrite"]),
        false,
    ) || options.get_bool(
        &Name::from_components(["trace", "Meta", "Tactic", "simp", "discharge"]),
        false,
    )
}

fn syntax_enables_simp_trace(syntax: &Syntax) -> bool {
    let rewrite = Name::from_components(["trace", "Meta", "Tactic", "simp", "rewrite"]);
    let discharge = Name::from_components(["trace", "Meta", "Tactic", "simp", "discharge"]);
    let mut pending = vec![syntax];
    while let Some(node) = pending.pop() {
        if let Syntax::Node { kind, args, .. } = node {
            if (kind == &parser_kind(&["Tactic", "set_option"])
                || kind == &parser_kind(&["Term", "set_option"]))
                && let [
                    _,
                    Syntax::Ident { val: name, .. },
                    _,
                    Syntax::Atom { val, .. },
                    _,
                    _,
                ] = args.as_slice()
                && val == "true"
                && (*name == rewrite || *name == discharge)
            {
                return true;
            }
            pending.extend(args);
        }
    }
    false
}

fn contains_tactic_block(syntax: &Syntax) -> bool {
    let mut pending = vec![syntax];
    while let Some(node) = pending.pop() {
        if let Syntax::Node { kind, args, .. } = node {
            if kind == &parser_kind(&["Term", "byTactic"]) {
                return true;
            }
            pending.extend(args);
        }
    }
    false
}

/// Whether `syntax` under `options` may emit an observable raw trace and therefore needs
/// the observed elaboration route (`fln-trace-options-cz38`).
pub fn may_emit_trace(syntax: &Syntax, options: &fln_core::options::KVMap) -> bool {
    if contains_trace(syntax) {
        return true;
    }
    (options_enable_simp_trace(options) || syntax_enables_simp_trace(syntax))
        && contains_tactic_block(syntax)
}

/// A caller with no output channel must refuse, not lose an observable trace.
pub fn contains_trace(syntax: &Syntax) -> bool {
    let mut pending = vec![syntax];
    while let Some(syntax) = pending.pop() {
        if let Syntax::Node { kind, args, .. } = syntax {
            if is_parser_kind(kind, &["Tactic", "traceState"])
                || is_parser_kind(kind, &["Tactic", "traceMessage"])
                || is_parser_kind(kind, &["Tactic", "Conv", "convTrace_state"])
                // An information message's producers report through the same channel.
                || is_parser_kind(kind, &["Tactic", "simpTrace"])
                || is_parser_kind(kind, &["Tactic", "simpAllTrace"])
                || is_parser_kind(kind, &["Tactic", "dsimpTrace"])
            {
                return true;
            }
            pending.extend(args);
        }
    }
    false
}

#[cfg(test)]
mod tests {
    use super::*;
    fn event() -> SourceTrace {
        SourceTrace {
            at: 0,
            content: TraceContent::Goals(Vec::new()),
            scope: SourceScope::default(),
        }
    }
    #[test]
    fn snapshots_share_only_raw_traces_and_keep_a_non_refundable_bound() {
        let mut log = TraceLog::default();
        log.enable();
        let prior = log.clone();
        log.append(event()).unwrap();
        assert_eq!(prior.collect().unwrap().len(), 1);
        for _ in 1..MAX_EVENTS {
            prior.append(event()).unwrap();
        }
        assert!(matches!(
            log.append(event()),
            Err(NatDefinitionElabError::Inference(
                SourceInferenceError::ResourceLimit
            ))
        ));
        assert_eq!(log.collect().unwrap().len(), MAX_EVENTS);
        let mut independent = TraceLog::default();
        independent.enable();
        assert!(independent.collect().unwrap().is_empty());
    }
    #[test]
    fn a_missing_diagnostic_channel_does_not_silently_ignore_a_trace() {
        assert!(matches!(
            TraceLog::default().append(event()),
            Err(NatDefinitionElabError::Inference(
                SourceInferenceError::Tactic(tactics::TacticError::UnsupportedTactic(_))
            ))
        ));
    }
    #[test]
    fn literal_trace_capacity_is_shared_and_failure_atomic() {
        let mut log = TraceLog::default();
        log.enable();
        let snapshot = log.clone();
        for _ in 0..4 {
            let mut message = event();
            message.content = TraceContent::Message("x".repeat(MAX_MESSAGE_BYTES / 4));
            log.append(message).unwrap();
        }
        let mut extra = event();
        extra.content = TraceContent::Message("x".into());
        assert!(matches!(
            snapshot.append(extra),
            Err(NatDefinitionElabError::Inference(
                SourceInferenceError::ResourceLimit
            ))
        ));
        assert_eq!(snapshot.collect().unwrap().len(), 4);
        let mut independent = TraceLog::default();
        independent.enable();
        independent.append(event()).unwrap();
        assert_eq!(independent.collect().unwrap().len(), 1);
    }
}
