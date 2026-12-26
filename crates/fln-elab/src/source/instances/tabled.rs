//! Shared instance generators and transactional consumers.
//!
//! A completed-answer cache alone cannot implement the pin's search order.
//! All consumers waiting on a query see every new answer, and their resumption
//! stack runs before the next generator (Lean/Meta/SynthInstance.lean `consume`,
//! `addAnswer`, `resume`, `step`). This matters when a later prerequisite rules
//! out an answer that an earlier sibling has also consumed.
use super::*;
use std::collections::HashMap;
use std::rc::Rc;

const MAX_TABLE_EVENTS: usize = MAX_CANDIDATE_ATTEMPTS * 16;
const MAX_TABLE_KEY_UNITS: usize = 65_536;
const MAX_SYNTH_CACHE_ENTRIES: usize = 1024;

struct Answer {
    value: Expr,
    type_: Expr,
    size: u64,
}

struct Consumer {
    query: usize,
    context: Context,
    value: Expr,
    subgoals: Vec<MVarId>,
    depth: usize,
    size: u64,
}

struct Waiter {
    consumer: Rc<Consumer>,
    goal: Rc<Frame>,
    size_copies: u64,
}

struct Query {
    frame: Rc<Frame>,
    answers: Vec<Rc<Answer>>,
    waiters: Vec<Rc<Waiter>>,
}

struct Generator {
    query: usize,
    cursor: usize,
    depth: usize,
}

enum Progress {
    Continue,
    Finished(SearchResult),
    Unsupported,
}

#[derive(Default)]
struct Search {
    queries: Vec<Query>,
    keys: HashMap<Expr, Vec<(table::Key, usize)>>,
    all_keys: Vec<(table::Key, usize)>,
    generators: Vec<Generator>,
    resumes: Vec<(Rc<Waiter>, Rc<Answer>)>,
    attempts: usize,
    events: usize,
    key_units: usize,
    root_telescope: Vec<LocalDecl>,
    /// Pure-`std` Tarjan SCC dependency graph & telemetry for Subsumption-SLG
    /// (beads `fln-rc1218-bridge-program-gtxv.55` & `.56`).
    slg_deps: crate::instances::slg_table::SlgDependencyGraph,
    subsumption_active: bool,
    table_hits: u64,
    subsumption_reuses: u64,
    scc_cycles: u64,
    /// Ground `(lhs, rhs)` pairs already checked by K1 at `Default` unfolding
    /// inside this search's fixed `ambient` local context (`true` = refuted,
    /// `false` = equal/deferred), skipping repeated `Instances`-transparency
    /// unification of reflexive candidates (`instCoeT`, `instCoeHTCT`,
    /// `instCoeHTC`, `instCoeOTC`, `instCoeTC`, `HAppend`, etc.).
    reflexive_refuted: HashMap<(Expr, Expr), bool>,
    /// Ground `(value, actual)` of a solved root query (`query == 0`), for
    /// optional publication into `Context::synth_instance_cache`.
    solved_root: Option<(Expr, Expr)>,
}

/// If `candidate` is a global instance whose conclusion applies the same
/// bound variable to two distinct argument positions (e.g. `instCoeT`,
/// `instCoeHTCT`, `instCoeHTC`, `instCoeOTC`, `instCoeTC`), and the matching
/// positions in `target` are distinct ground expressions, return those pairs.
fn reflexive_candidate_pairs(
    env: &Environment,
    candidate: &Candidate,
    target: &Expr,
) -> Vec<(Expr, Expr)> {
    let Candidate::Global(name) = candidate else {
        return Vec::new();
    };
    let Some(info) = env.find(name) else {
        return Vec::new();
    };
    let mut cursor = &info.constant_val().type_;
    let mut depth = 0usize;
    while let ExprNode::ForallE { body, .. } = cursor.node() {
        if depth >= 32 {
            return Vec::new();
        }
        depth += 1;
        cursor = body;
    }
    let (cand_head, cand_args) = operators::spine(cursor);
    let (target_head, target_args) = operators::spine(target);
    let (ExprNode::Const { name: cn, .. }, ExprNode::Const { name: tn, .. }) =
        (cand_head.node(), target_head.node())
    else {
        return Vec::new();
    };
    if cn != tn || cand_args.len() != target_args.len() {
        return Vec::new();
    }
    let mut pairs = Vec::new();
    for i in 0..cand_args.len() {
        let ExprNode::BVar { idx: bi } = cand_args[i].node() else {
            continue;
        };
        let ti = &target_args[i];
        if ti.has_expr_mvar() || ti.has_level_mvar() || ti.has_loose_bvars() {
            continue;
        }
        for j in (i + 1)..cand_args.len() {
            let ExprNode::BVar { idx: bj } = cand_args[j].node() else {
                continue;
            };
            if bi != bj {
                continue;
            }
            let tj = &target_args[j];
            if tj == ti || tj.has_expr_mvar() || tj.has_level_mvar() || tj.has_loose_bvars() {
                continue;
            }
            pairs.push((ti.clone(), tj.clone()));
        }
    }
    pairs
}

fn restore(context: &mut Context, saved: &Context) {
    let spent = context.txn.budget.heartbeats_consumed;
    *context = saved.clone();
    context.txn.budget.heartbeats_consumed = spent;
}

impl Search {
    fn event(&mut self, context: &mut Context) -> Result<(), NatDefinitionElabError> {
        context.tick()?;
        self.events += 1;
        if self.events > MAX_TABLE_EVENTS {
            return Err(failure(SourceInferenceError::ResourceLimit));
        }
        Ok(())
    }

    fn find_query(
        &mut self,
        context: &mut Context,
        key: &table::Key,
    ) -> Result<Option<usize>, NatDefinitionElabError> {
        if let Some(bucket) = self.keys.get(key.bucket()) {
            for (stored, index) in bucket {
                context.tick()?;
                if stored == key {
                    self.table_hits += 1;
                    return Ok(Some(*index));
                }
            }
        }
        // Subsumption-Tabled SLG reuse (`G ⪯ G'`) in Sound/Frontier mode when enabled:
        // consult the injected Rank-14 Roaring+Leapfrog `CompiledDTree` index (or pure-std
        // fallback) for a previously tabled generator in the identical local scope whose
        // pattern subsumes `key` and already holds a ground verified answer.
        if self.subsumption_active && !self.all_keys.is_empty() {
            let mode = fln_core::mode::Mode::Sound;
            let norm_budget = fln_core::level_norm::LevelNormBudget::default();
            let candidates: Vec<usize> = if let Some(ext) = context.source_scope.subsumption_index {
                let indexed: Vec<(Expr, usize)> = self
                    .all_keys
                    .iter()
                    .filter(|(_, idx)| !self.queries[*idx].answers.is_empty())
                    .map(|(k, idx)| (k.bucket().clone(), *idx))
                    .collect();
                if indexed.is_empty() {
                    Vec::new()
                } else {
                    (ext.0)(&indexed, key.bucket())
                }
            } else {
                self.all_keys
                    .iter()
                    .filter(|(_, idx)| !self.queries[*idx].answers.is_empty())
                    .map(|(_, idx)| *idx)
                    .collect()
            };
            for idx in candidates {
                context.tick()?;
                if let Some((stored, _)) = self.all_keys.get(idx)
                    && stored.same_scope_and_ancestors(key)
                    && crate::instances::slg_table::goal_subsumes(
                        stored.bucket(),
                        key.bucket(),
                        mode,
                        norm_budget,
                    )
                {
                    self.subsumption_reuses += 1;
                    return Ok(Some(idx));
                }
            }
        }
        Ok(None)
    }

    fn query(
        &mut self,
        context: &mut Context,
        frame: Rc<Frame>,
        key: table::Key,
        depth: usize,
    ) -> Result<Option<usize>, NatDefinitionElabError> {
        if let Some(index) = self.find_query(context, &key)? {
            return Ok(Some(index));
        }
        if depth >= MAX_SEARCH_DEPTH || self.queries.len() >= MAX_CANDIDATE_ATTEMPTS {
            return Err(failure(SourceInferenceError::ResourceLimit));
        }
        if key.units() > MAX_TABLE_KEY_UNITS.saturating_sub(self.key_units) {
            return Ok(None);
        }
        self.event(context)?;
        self.key_units += key.units();
        let index = self.queries.len();
        self.all_keys.push((key.clone(), index));
        self.keys
            .entry(key.bucket().clone())
            .or_default()
            .push((key, index));
        self.slg_deps.add_node(index);
        self.queries.push(Query {
            frame,
            answers: Vec::new(),
            waiters: Vec::new(),
        });
        self.generators.push(Generator {
            query: index,
            cursor: 0,
            depth,
        });
        Ok(Some(index))
    }

    fn consume(
        &mut self,
        context: &mut Context,
        mut consumer: Consumer,
        registry: &InstanceRegistry,
        ambient: &LocalContext,
    ) -> Result<Progress, NatDefinitionElabError> {
        let mut remaining = false;
        for goal in &consumer.subgoals {
            context.tick()?;
            if context.txn.mvars.is_assigned(goal) {
                continue;
            }
            remaining = true;
            let mut trial = context.clone();
            let child = trial.instance_frame(goal.clone(), registry, ambient, None, false);
            context.txn.budget.heartbeats_consumed = trial.txn.budget.heartbeats_consumed;
            let Some(child) = child? else {
                continue;
            };
            *context = trial;
            if !self.root_telescope.is_empty()
                && !table::independent_ground_target(context, &child, &self.root_telescope)?
            {
                return Ok(Progress::Unsupported);
            }
            let Some(key) = table::shared_key(context, &child, false)? else {
                return Ok(Progress::Unsupported);
            };
            let child = Rc::new(child);
            // `consume` at the pin tries the complete function type BEFORE
            // removing unused arguments. A direct recursive root therefore
            // waits on itself. On a miss, every introduced binder is unused
            // in this admitted ground fragment, so the child generator uses
            // the body-only key. Its own descendants no longer carry the
            // root telescope (`removeUnusedArguments?`, SynthInstance.lean).
            let existing = if consumer.query == 0 && !self.root_telescope.is_empty() {
                let full = key.clone().with_root_telescope(&self.root_telescope);
                self.find_query(context, &full)?
            } else {
                None
            };
            let previous_queries = self.queries.len();
            let query = match existing {
                Some(query) => Some(query),
                None => self.query(context, Rc::clone(&child), key, consumer.depth + 1)?,
            };
            let Some(query) = query else {
                return Ok(Progress::Unsupported);
            };
            if self.slg_deps.creates_cycle(consumer.query, query) {
                self.scc_cycles += 1;
            }
            self.slg_deps.add_dependency(consumer.query, query);
            // On the first reduced-key miss, the pin prepends a body goal to
            // the original function goal. Both consume the canonical answer;
            // later reduced-key hits replay it only once. Retain this cost
            // even though the ground fragment needs no synthetic transformer.
            let size_copies = if consumer.query == 0
                && !self.root_telescope.is_empty()
                && self.queries.len() > previous_queries
            {
                2
            } else {
                1
            };
            consumer.context = context.clone();
            let waiter = Rc::new(Waiter {
                consumer: Rc::new(consumer),
                goal: child,
                size_copies,
            });
            self.event(context)?;
            // Existing answers are pushed in discovery order. The last one
            // resumes first, exactly as a consumer of a pinned table entry.
            let answers = self.queries[query].answers.clone();
            for answer in answers {
                self.event(context)?;
                self.resumes.push((Rc::clone(&waiter), answer));
            }
            self.queries[query].waiters.push(waiter);
            return Ok(Progress::Continue);
        }
        if remaining {
            // The complete candidate has not determined any ready input.
            return Ok(Progress::Continue);
        }
        if consumer.size >= context.instance_max_result_size() {
            return Ok(Progress::Continue);
        }

        let frame = Rc::clone(&self.queries[consumer.query].frame);
        let value = context.instantiate(&consumer.value)?;
        // The selected dictionary can retain a reducible alias that its
        // requested target unfolded during matching. The pin deduplicates by
        // the dictionary's inferred type, so the target is not a substitute.
        let Some(actual) = context.known_type(&value)? else {
            return Ok(Progress::Unsupported);
        };
        let actual = context.instantiate(&actual)?;
        if value.has_expr_mvar()
            || value.has_level_mvar()
            || actual.has_expr_mvar()
            || actual.has_level_mvar()
        {
            // Replaying a non-ground answer requires abstracting its complete
            // metavariable graph. Leave that fragment to the existing search.
            return Ok(Progress::Unsupported);
        }
        context.txn.lctx = frame.base.txn.lctx.clone();
        let expected = context.instantiate(&frame.expected)?;
        match context.reconcile_instance_outputs(&frame, actual.clone(), expected) {
            Ok(()) => {}
            Err(error) if nonmatch(&error) => {
                // In particular, a selected outer outParam mismatch must not
                // be rescued by a lower-priority generator candidate.
                return Ok(if consumer.query == 0 {
                    Progress::Finished(SearchResult::Failed)
                } else {
                    Progress::Continue
                });
            }
            Err(error) => return Err(error),
        }
        let value = context.instantiate(&value)?;
        if consumer.query == 0 {
            let closed = context.close_instance_answer(&frame, value.clone())?;
            context.assign_instance_answer(&frame, closed)?;
            if frame.binders.is_empty()
                && !value.has_expr_mvar()
                && !value.has_level_mvar()
                && !actual.has_expr_mvar()
                && !actual.has_level_mvar()
            {
                self.solved_root = Some((value, actual));
            }
            return Ok(Progress::Finished(SearchResult::Solved));
        }

        // The pin deduplicates completed answers by their instantiated type,
        // not by dictionary value; classes with fixed inputs are canonical.
        for answer in &self.queries[consumer.query].answers {
            context.tick()?;
            if answer.type_ == actual {
                return Ok(Progress::Continue);
            }
        }
        self.event(context)?;
        let answer = Rc::new(Answer {
            value,
            type_: actual,
            size: consumer.size.saturating_add(1),
        });
        self.queries[consumer.query]
            .answers
            .push(Rc::clone(&answer));
        let waiters = self.queries[consumer.query].waiters.clone();
        for waiter in waiters {
            self.event(context)?;
            self.resumes.push((waiter, Rc::clone(&answer)));
        }
        Ok(Progress::Continue)
    }

    fn step(
        &mut self,
        context: &mut Context,
        registry: &InstanceRegistry,
        ambient: &LocalContext,
    ) -> Result<Progress, NatDefinitionElabError> {
        if let Some((waiter, answer)) = self.resumes.pop() {
            restore(context, &waiter.consumer.context);
            if !table::replay_outputs(context, &waiter.goal, &answer.type_)? {
                return Ok(Progress::Continue);
            }
            context.assign_instance_answer(&waiter.goal, answer.value.clone())?;
            return self.consume(
                context,
                Consumer {
                    query: waiter.consumer.query,
                    context: context.clone(),
                    value: waiter.consumer.value.clone(),
                    subgoals: waiter.consumer.subgoals.clone(),
                    depth: waiter.consumer.depth,
                    size: waiter
                        .consumer
                        .size
                        .saturating_add(answer.size.saturating_mul(waiter.size_copies)),
                },
                registry,
                ambient,
            );
        }

        let Some(generator) = self.generators.last_mut() else {
            return Ok(Progress::Finished(SearchResult::Failed));
        };
        let query = generator.query;
        let depth = generator.depth;
        let frame = Rc::clone(&self.queries[query].frame);
        if !frame.resumable && !self.queries[query].answers.is_empty() {
            self.generators.pop();
            return Ok(Progress::Continue);
        }
        let Some(candidate) = frame.candidates.get(generator.cursor).cloned() else {
            self.generators.pop();
            return Ok(Progress::Continue);
        };
        generator.cursor += 1;
        self.attempts += 1;
        if self.attempts > MAX_CANDIDATE_ATTEMPTS {
            return Err(failure(SourceInferenceError::ResourceLimit));
        }
        restore(context, &frame.base);
        if frame.binders.is_empty() && frame.base.txn.lctx.len() == ambient.len() {
            let eq_pairs = reflexive_candidate_pairs(&context.txn.env, &candidate, &frame.target);
            if !eq_pairs.is_empty() {
                for (lhs, rhs) in eq_pairs {
                    let cached = self
                        .reflexive_refuted
                        .get(&(lhs.clone(), rhs.clone()))
                        .or_else(|| self.reflexive_refuted.get(&(rhs.clone(), lhs.clone())))
                        .copied();
                    let refuted = match cached {
                        Some(refuted) => refuted,
                        None => {
                            // `Instances` transparency unfolds a strict subset of `Default`.
                            // When K1 positively refutes `lhs =?= rhs` at `Default` unfolding,
                            // no `Instances`-transparency unification of this reflexive
                            // candidate can ever succeed.
                            let refuted = matches!(
                                context.kernel_conversion(lhs.clone(), rhs.clone(), false)?,
                                coercions::Conversion::Refuted(_)
                            );
                            self.reflexive_refuted.insert((lhs, rhs), refuted);
                            refuted
                        }
                    };
                    if refuted {
                        return Ok(Progress::Continue);
                    }
                }
            }
        }
        let expansion = match context.expand_instance(&candidate, &frame.target, false, registry) {
            Ok(Some(expansion)) => expansion,
            Ok(None) => return Ok(Progress::Continue),
            Err(error) if nonmatch(&error) => return Ok(Progress::Continue),
            Err(error) => return Err(error),
        };
        self.consume(
            context,
            Consumer {
                query,
                context: context.clone(),
                value: expansion.value,
                subgoals: expansion.subgoals,
                depth,
                size: 0,
            },
            registry,
            ambient,
        )
    }
}

fn cacheable_root_key(key: &Expr) -> bool {
    if key.has_expr_mvar() || key.has_level_mvar() {
        return false;
    }
    let mut cursor = key;
    while let ExprNode::App { f, a } = cursor.node() {
        if !matches!(a.node(), ExprNode::BVar { idx: 0 }) && a.has_loose_bvars() {
            return false;
        }
        cursor = f;
    }
    !cursor.has_loose_bvars()
}

/// Collect every `FVarId` transitively referenced by `roots` (including through
/// local parameter types) and verify each is a ground non-`let` parameter in
/// `ambient`. Returns `None` if any referenced local is missing, `let`-bound,
/// or has open metavariables in its type.
fn collect_ambient_fvar_types(
    ambient: &LocalContext,
    roots: &[&Expr],
) -> Option<Vec<(FVarId, Expr)>> {
    const MAX_FVAR_WALK: usize = 4096;
    if roots.iter().all(|expr| !expr.has_fvar()) {
        return Some(Vec::new());
    }
    let mut stack: Vec<Expr> = roots
        .iter()
        .filter(|expr| expr.has_fvar())
        .map(|expr| (*expr).clone())
        .collect();
    let mut seen_expr = HashSet::new();
    let mut seen_fvars = HashSet::new();
    let mut result = Vec::new();
    while let Some(expr) = stack.pop() {
        if !expr.has_fvar() || !seen_expr.insert(expr.allocation_identity()) {
            continue;
        }
        if seen_expr.len() > MAX_FVAR_WALK {
            return None;
        }
        match expr.node() {
            ExprNode::FVar { id } => {
                if !seen_fvars.insert(id.clone()) {
                    continue;
                }
                let local = ambient.find(id)?;
                if local.value.is_some()
                    || local.type_.has_expr_mvar()
                    || local.type_.has_level_mvar()
                {
                    return None;
                }
                if local.type_.has_fvar() {
                    stack.push(local.type_.clone());
                }
                result.push((id.clone(), local.type_.clone()));
            }
            ExprNode::App { f, a } => {
                if a.has_fvar() {
                    stack.push(a.clone());
                }
                if f.has_fvar() {
                    stack.push(f.clone());
                }
            }
            ExprNode::Lam {
                binder_type, body, ..
            }
            | ExprNode::ForallE {
                binder_type, body, ..
            } => {
                if body.has_fvar() {
                    stack.push(body.clone());
                }
                if binder_type.has_fvar() {
                    stack.push(binder_type.clone());
                }
            }
            ExprNode::LetE {
                type_, value, body, ..
            } => {
                if body.has_fvar() {
                    stack.push(body.clone());
                }
                if value.has_fvar() {
                    stack.push(value.clone());
                }
                if type_.has_fvar() {
                    stack.push(type_.clone());
                }
            }
            ExprNode::MData { expr, .. } | ExprNode::Proj { expr, .. } if expr.has_fvar() => {
                stack.push(expr.clone());
            }
            _ => {}
        }
    }
    Some(result)
}

impl Context {
    fn synth_cache_matches_snapshot(&self) -> bool {
        self.synth_instance_cache
            .snapshot
            .as_ref()
            .is_some_and(|snapshot| self.synth_snapshot_is_current(snapshot))
    }

    /// What an instance search reads besides its goal.
    pub(super) fn synth_snapshot(&self) -> SynthCacheSnapshot {
        (
            self.txn.env.clone(),
            self.source_scope.instance_scopes.clone(),
            self.txn.options.clone(),
            self.instance_max_result_size(),
            self.tactic_transparency,
            self.max_synth_pending_depth(),
            self.synth_pending_depth,
        )
    }

    pub(super) fn synth_snapshot_is_current(&self, snapshot: &SynthCacheSnapshot) -> bool {
        let (
            env,
            scopes,
            options,
            max_result_size,
            tactic_transparency,
            max_synth_pending_depth,
            synth_pending_depth,
        ) = snapshot;
        env.has_same_snapshot(&self.txn.env)
            && scopes == &self.source_scope.instance_scopes
            && options == &self.txn.options
            && *max_result_size == self.instance_max_result_size()
            && *tactic_transparency == self.tactic_transparency
            && *max_synth_pending_depth == self.max_synth_pending_depth()
            && *synth_pending_depth == self.synth_pending_depth
    }

    /// Conservatively check whether `ambient` contains any eligible local
    /// instance for *any* class (root or prerequisite). Returning `true`
    /// disables the cross-call ground cache for this query.
    fn ambient_has_any_local_instance(
        &mut self,
        ambient: &LocalContext,
        registry: &InstanceRegistry,
    ) -> Result<bool, NatDefinitionElabError> {
        for local in ambient.decls() {
            self.tick()?;
            if self.is_matrix_hypothesis(local)
                || self.excluded_local_instances.contains(&local.id)
                || (local.value.is_some() && self.is_matrix_input_column(&local.user_name))
            {
                continue;
            }
            if self.may_be_local_instance(local, registry)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Whether `local` could serve as an instance of some class, or that is not certain.
    pub(in crate::source) fn may_be_local_instance(
        &mut self,
        local: &LocalDecl,
        registry: &InstanceRegistry,
    ) -> Result<bool, NatDefinitionElabError> {
        if local.binder_info == BinderInfo::InstImplicit {
            return Ok(true);
        }
        let mut head = &local.type_;
        let mut under_forall = false;
        let mut has_args = false;
        loop {
            match head.node() {
                ExprNode::ForallE { body, .. } => {
                    under_forall = true;
                    has_args = false;
                    head = body;
                }
                ExprNode::MData { expr: body, .. } => head = body,
                ExprNode::App { f, .. } => {
                    has_args = true;
                    head = f;
                    while let ExprNode::App { f, .. } = head.node() {
                        head = f;
                    }
                    break;
                }
                _ => break,
            }
        }
        match head.node() {
            ExprNode::Const { name, .. } => {
                if registry.is_class(name) {
                    return Ok(true);
                }
                match self.txn.env.find(name) {
                    Some(ConstantInfo::Defn(def)) => {
                        let reducible_or_matcher = def.safety == DefinitionSafety::Safe
                            && ((has_args
                                && crate::source::matcher::journal::matcher_shaped(name))
                                || UnificationTransparency::Abbreviations
                                    .can_unfold(&self.txn.env, name, def.hints)
                                    .map_err(|problem| {
                                        failure(SourceInferenceError::Unification(Box::new(
                                            UnificationError::Reducibility(problem),
                                        )))
                                    })?);
                        if reducible_or_matcher {
                            if under_forall {
                                return Ok(true);
                            }
                            if self.local_instance_class(&local.type_, registry)?.is_some() {
                                return Ok(true);
                            }
                        }
                    }
                    Some(ConstantInfo::Rec(_) | ConstantInfo::Quot(_)) => {
                        return Ok(true);
                    }
                    _ => {}
                }
            }
            ExprNode::Sort { .. } | ExprNode::Lit { .. } | ExprNode::BVar { .. } => {}
            ExprNode::FVar { .. } => {}
            _ => return Ok(true),
        }
        Ok(false)
    }

    fn lookup_synth_cache(
        &self,
        key: &Expr,
        ambient: &LocalContext,
    ) -> Option<Option<(Expr, Expr)>> {
        if !self.synth_cache_matches_snapshot() {
            return None;
        }
        let bucket = self.synth_instance_cache.entries.get(key)?;
        for entry in bucket {
            let compatible = entry.fvar_types.iter().all(|(id, ty)| {
                ambient
                    .find(id)
                    .is_some_and(|local| local.value.is_none() && local.type_ == *ty)
            });
            if compatible {
                return Some(entry.answer.clone());
            }
        }
        None
    }

    fn remember_synth_cache(
        &mut self,
        key: Expr,
        answer: Option<(Expr, Expr)>,
        ambient: &LocalContext,
    ) {
        let fvar_types = match &answer {
            Some((value, actual)) => collect_ambient_fvar_types(ambient, &[&key, value, actual]),
            None => collect_ambient_fvar_types(ambient, &[&key]),
        };
        let Some(fvar_types) = fvar_types else {
            return;
        };
        let changed = (!self.synth_cache_matches_snapshot()).then(|| self.synth_snapshot());
        let cache = std::sync::Arc::make_mut(&mut self.synth_instance_cache);
        if changed.is_some() {
            cache.entries.clear();
            cache.count = 0;
            cache.snapshot = changed;
        }
        if cache.count >= MAX_SYNTH_CACHE_ENTRIES {
            return;
        }
        let bucket = cache.entries.entry(key).or_default();
        if bucket.iter().any(|entry| entry.fvar_types == fvar_types) {
            return;
        }
        bucket.push(CachedSynthAnswer { answer, fvar_types });
        cache.count += 1;
    }

    pub(super) fn search_instances_tabled(
        &mut self,
        root: MVarId,
        registry: &InstanceRegistry,
    ) -> Result<Option<SearchResult>, NatDefinitionElabError> {
        let ambient = self
            .txn
            .mvars
            .get_decl(&root)
            .ok_or_else(|| failure(SourceInferenceError::Scope))?
            .lctx
            .clone();
        let Some(ready) = self.prepare_instance_frame(root, registry, None, true)? else {
            return Ok(Some(SearchResult::Stuck));
        };
        if !ready.prepared.input_mvars.is_empty() {
            return Ok(None);
        }
        let synod_mode = if self.source_scope.synod_faithful {
            fln_core::mode::Mode::Faithful
        } else {
            fln_core::mode::Mode::Sound
        };
        let subsumption_active = crate::instances::slg_table::synod_subsumption_active(synod_mode);
        // Consult the cross-call ground synthesis cache BEFORE scanning
        // `ambient` for local candidates, narrowing the discrimination tree,
        // or cloning the entire `Context` into `Frame::base`.
        let candidate_cache_key = (ready.binders.is_empty()
            && self.equations.is_empty()
            && cacheable_root_key(&ready.prepared.key))
        .then(|| {
            if subsumption_active {
                crate::instances::slg_table::normalize_expr_levels(
                    &ready.prepared.key,
                    fln_core::level_norm::LevelNormBudget::default(),
                )
                .unwrap_or_else(|_| ready.prepared.key.clone())
            } else {
                ready.prepared.key.clone()
            }
        });
        let mut ambient_has_local: Option<bool> = None;
        let cache_exact_ground = candidate_cache_key.is_some()
            && ready.prepared.key == ready.prepared.expected
            && !ready.prepared.expected.has_expr_mvar()
            && !ready.prepared.expected.has_level_mvar();
        if let Some(ref key) = candidate_cache_key
            && let Some(cached) = self.lookup_synth_cache(key, &ambient)
        {
            let has_local = self.ambient_has_any_local_instance(&ambient, registry)?;
            ambient_has_local = Some(has_local);
            if !has_local {
                match cached {
                    None if cache_exact_ground => {
                        self.tick()?;
                        return Ok(Some(SearchResult::Failed));
                    }
                    None => {}
                    Some((value, actual)) => {
                        self.tick()?;
                        self.txn.lctx = ambient;
                        let expected = self.instantiate(&ready.prepared.expected)?;
                        let reconciled = if !expected.has_expr_mvar()
                            && !expected.has_level_mvar()
                            && expected == actual
                        {
                            Ok(())
                        } else {
                            self.reconcile_instance_outputs_for_key(
                                &ready.prepared.key,
                                actual,
                                expected,
                            )
                        };
                        return match reconciled {
                            Ok(()) => {
                                self.txn
                                    .assign_mvar(
                                        ready.goal,
                                        value,
                                        AssignmentJustification::InstanceSearch {
                                            class_name: ready.class,
                                        },
                                    )
                                    .map(|_| ())
                                    .map_err(|error| {
                                        failure(SourceInferenceError::Unification(Box::new(
                                            UnificationError::Metavariable(error),
                                        )))
                                    })?;
                                Ok(Some(SearchResult::Solved))
                            }
                            Err(error) if nonmatch(&error) => Ok(Some(SearchResult::Failed)),
                            Err(error) => Err(error),
                        };
                    }
                }
            }
        }
        let first = self.finish_instance_frame(ready, registry, &ambient, None)?;
        let cache_key = if let Some(key) = candidate_cache_key {
            if first
                .candidates
                .iter()
                .any(|c| matches!(c, Candidate::Local(_)))
            {
                None
            } else {
                let has_local = match ambient_has_local {
                    Some(v) => v,
                    None => self.ambient_has_any_local_instance(&ambient, registry)?,
                };
                (!has_local).then_some(key)
            }
        } else {
            None
        };
        let Some(key) = table::shared_key(self, &first, true)? else {
            return Ok(None);
        };
        let mut search = Search {
            root_telescope: first.binders.clone(),
            subsumption_active,
            ..Search::default()
        };
        if search.query(self, Rc::new(first), key, 0)?.is_none() {
            return Ok(None);
        }
        loop {
            self.tick()?;
            match search.step(self, registry, &ambient)? {
                Progress::Continue => {}
                Progress::Finished(result) => {
                    if let Some(sink) = &self.source_scope.trace_sink {
                        let scc_count = search
                            .scc_cycles
                            .max(search.slg_deps.cyclic_sccs().len() as u64);
                        sink.emit(fln_core::trace_port::TraceRecord::new(
                            fln_core::trace_port::TracePhaseTag::InstanceSearch,
                            fln_core::trace_port::TraceEventKind::InstanceSearch,
                            fln_core::trace_port::TraceCompleteness::Observed,
                            format!(
                                "synod_slg mode={:?} subsumption={} table_hits={} subsumption_reuses={} scc_cycles={} result={result:?}",
                                synod_mode,
                                search.subsumption_active,
                                search.table_hits,
                                search.subsumption_reuses,
                                scc_count,
                            ),
                        ));
                    }
                    match result {
                        SearchResult::Solved => {
                            if let Some(key) = cache_key
                                && let Some((value, actual)) = search.solved_root
                            {
                                self.remember_synth_cache(key, Some((value, actual)), &ambient);
                            }
                        }
                        SearchResult::Failed if cache_exact_ground => {
                            if let Some(key) = cache_key {
                                self.remember_synth_cache(key, None, &ambient);
                            }
                        }
                        _ => {}
                    }
                    return Ok(Some(result));
                }
                Progress::Unsupported => return Ok(None),
            }
        }
    }
}
