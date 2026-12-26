//! Operators on operands of known types.
//!
//! What `a + b` elaborates to is settled by the types of `a` and `b` once they are known, down to
//! the instance: `HAdd.hAdd Nat Nat Nat (instHAdd Nat instAddNat) a b`. The ordinary way there
//! creates an unknown for each implicit argument, checks both operands against them with coercions
//! in reserve, and searches for the instance. A file asks the same few questions in every theorem,
//! so each answer is worked out once, for operands that are plain variables, and kept.
//!
//! An answer is worked out in a context made from the [`Question`] alone, and is therefore the same
//! whoever asks. It is given again while the environment still agrees with everything that was read
//! on the way ([`Observations`]), for the heartbeats it took the first time. So neither the result
//! nor its cost tells whether it was kept, and no order of theorems or threads shows.
//!
//! The kernel checks the declaration that uses an answer like any other.

use super::*;
use crate::instances::scoped::ActiveScopes;
use fln_core::level::LevelView;
use fln_env::observation::Observations;
use std::cell::RefCell;
use std::collections::HashMap;
use std::sync::Arc;

/// Files with more questions than this start over.
const MAX_KEPT: usize = 512;
/// Operand types that mention more local variables than this are elaborated in the ordinary way.
const MAX_LOCALS: usize = 24;

#[derive(Clone, PartialEq, Eq, Hash)]
enum Asked {
    /// `function a b` for `a : left` and `b : right`.
    Application {
        function: Name,
        left: Expr,
        right: Expr,
    },
    /// Whether `class type_ type_ type_` has an instance.
    Homogeneous { class: Name, type_: Expr },
}

/// Everything besides the environment that an answer depends on.
struct Question {
    asked: Asked,
    /// The local variables the types mention and all local instances, in order. The one at `i` is
    /// called [`stand_in`]`(i)` in every type.
    locals: Vec<(Expr, BinderInfo)>,
    level_params: Vec<Name>,
    settings: Settings,
}

#[derive(Clone, PartialEq)]
struct Settings {
    instance_scopes: ActiveScopes,
    options: KVMap,
    transparency: Option<UnificationTransparency>,
    synth_pending_depth: u64,
    synod_faithful: bool,
    allow_unsafe: bool,
    quasi_pattern_approx: bool,
    kernel: Budget,
}

#[derive(Clone)]
enum Answer {
    /// The operator with its implicit arguments, and the type of its application.
    Applied {
        function: Expr,
        type_: Expr,
    },
    Exists(bool),
    /// The operand types alone do not settle it.
    Open,
}

struct Kept {
    locals: Vec<(Expr, BinderInfo)>,
    level_params: Vec<Name>,
    settings: Settings,
    environment: Environment,
    observations: Arc<Observations>,
    answer: Answer,
    heartbeats: u64,
}

#[derive(Default)]
struct Answers {
    kept: HashMap<Asked, Vec<Kept>>,
    count: usize,
}

thread_local! {
    static ANSWERS: RefCell<Answers> = RefCell::default();
}

fn stand_in(index: usize) -> FVarId {
    FVarId(Name::num(
        Name::from_components(["_fln_operand"]),
        index as u64,
    ))
}

fn is_open(expression: &Expr) -> bool {
    expression.has_expr_mvar() || expression.has_level_mvar() || expression.has_loose_bvars()
}

/// `expression` with each variable of `from` replaced by the one of `to` at its place.
fn renamed(
    expression: &Expr,
    from: &[FVarId],
    to: &[FVarId],
) -> Result<Expr, NatDefinitionElabError> {
    let mut result = expression.clone();
    for (from, to) in from.iter().zip(to) {
        if !result.has_fvar() {
            break;
        }
        result = result
            .abstract_fvar(from, 0)
            .and_then(|body| body.subst_loose(0, &[Expr::fvar(to.clone())]))
            .map_err(|_| failure(SourceInferenceError::Scope))?;
    }
    Ok(result)
}

fn local_variables(expression: &Expr, found: &mut Vec<FVarId>) {
    let mut pending = vec![expression.clone()];
    while let Some(expression) = pending.pop() {
        if !expression.has_fvar() {
            continue;
        }
        match expression.node() {
            ExprNode::FVar { id } => {
                if !found.contains(id) {
                    found.push(id.clone());
                }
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
                pending.push(expr.clone());
            }
            _ => {}
        }
    }
}

impl Question {
    /// The answer kept for this question that still holds in `environment`.
    fn kept(&self, environment: &Environment) -> Option<(Answer, u64)> {
        ANSWERS.with_borrow_mut(|answers| {
            let kept = answers.kept.get_mut(&self.asked)?.iter_mut().find(|kept| {
                kept.locals == self.locals
                    && kept.level_params == self.level_params
                    && kept.settings == self.settings
                    && environment.answers_as_vouched(
                        &kept.environment,
                        &kept.observations,
                        |journal| {
                            crate::reducibility::only_new_declarations_since(
                                environment,
                                &kept.environment,
                                journal,
                            )
                        },
                    )
            })?;
            environment.relies_on(&kept.observations);
            kept.environment = environment.observed().0;
            Some((kept.answer.clone(), kept.heartbeats))
        })
    }

    fn keep(
        self,
        environment: &Environment,
        observations: Arc<Observations>,
        answer: Answer,
        heartbeats: u64,
    ) {
        let kept = Kept {
            locals: self.locals,
            level_params: self.level_params,
            settings: self.settings,
            environment: environment.observed().0,
            observations,
            answer,
            heartbeats,
        };
        ANSWERS.with_borrow_mut(|answers| {
            if answers.count >= MAX_KEPT {
                *answers = Answers::default();
            }
            let same = answers.kept.entry(self.asked).or_default();
            // An answer to the same question that no longer holds makes room for this one.
            let before = same.len();
            same.retain(|old| {
                old.locals != kept.locals
                    || old.level_params != kept.level_params
                    || old.settings != kept.settings
            });
            answers.count = answers.count + 1 + same.len() - before;
            same.push(kept);
        });
    }

    /// A context that knows nothing but this question.
    fn context(&self, asker: &Context, environment: Environment) -> Context {
        let settings = &self.settings;
        let mut context = Context::new(&environment, settings.kernel);
        context.txn.options = settings.options.clone();
        context.txn.budget = asker.txn.budget.clone();
        context.txn.allow_unsafe = settings.allow_unsafe;
        context.txn.quasi_pattern_approx = settings.quasi_pattern_approx;
        context.source_scope.instance_scopes = settings.instance_scopes.clone();
        context.source_scope.synod_faithful = settings.synod_faithful;
        // An index of the same instances: it finds the answers faster, not other ones.
        context.source_scope.subsumption_index = asker.source_scope.subsumption_index;
        context.tactic_transparency = settings.transparency;
        context.synth_pending_depth = settings.synth_pending_depth;
        context.level_params = self.level_params.clone();
        for (index, (type_, binder_info)) in self.locals.iter().enumerate() {
            context.txn.lctx.add_param(
                stand_in(index),
                stand_in(index).0,
                type_.clone(),
                *binder_info,
            );
        }
        context
    }

    fn work_out(&self, context: &mut Context) -> Result<Answer, NatDefinitionElabError> {
        let (function, left, right) = match &self.asked {
            Asked::Homogeneous { class, type_ } => {
                return context
                    .homogeneous_instance(class, type_)
                    .map(Answer::Exists);
            }
            Asked::Application {
                function,
                left,
                right,
            } => (function, left, right),
        };
        let mut operand = |offset: usize, type_: &Expr| {
            let id = stand_in(self.locals.len() + offset);
            // The operands could be of a class type without being local instances.
            context.excluded_local_instances.insert(id.clone());
            context.txn.lctx.add_param(
                id.clone(),
                id.0.clone(),
                type_.clone(),
                BinderInfo::Default,
            );
            Typed {
                value: Expr::fvar(id),
                type_: type_.clone(),
            }
        };
        let operands = [operand(0, left), operand(1, right)];
        let function = context.constant(function)?;
        let applied = context.open_operator_application(&function, operands.clone(), None)?;
        context.flush(false)?;
        let value = context.instantiate(&applied.value)?;
        let type_ = context.instantiate(&applied.type_)?;
        if !context.equations.is_empty() || is_open(&value) || is_open(&type_) {
            return Ok(Answer::Open);
        }
        let ExprNode::App { f, a: second } = value.node() else {
            return Ok(Answer::Open);
        };
        let ExprNode::App {
            f: function,
            a: first,
        } = f.node()
        else {
            return Ok(Answer::Open);
        };
        let mut mentioned = Vec::new();
        local_variables(function, &mut mentioned);
        local_variables(&type_, &mut mentioned);
        let depends = |operand: &Typed| matches!(operand.value.node(), ExprNode::FVar { id } if mentioned.contains(id));
        if *first != operands[0].value
            || *second != operands[1].value
            || operands.iter().any(depends)
        {
            return Ok(Answer::Open);
        }
        Ok(Answer::Applied {
            function: function.clone(),
            type_,
        })
    }
}

impl Context {
    /// The question whether `asked` about `types`, with the variables that stand for its locals.
    fn closed_question(
        &mut self,
        types: &[&Expr],
        asked: impl FnOnce(&[Expr]) -> Asked,
    ) -> Result<Option<(Question, Vec<FVarId>)>, NatDefinitionElabError> {
        if types.iter().any(|type_| is_open(type_))
            || self.source_scope.trace_sink.is_some()
            || self.traces.enabled()
            || self.inspection.is_some()
        {
            return Ok(None);
        }
        let mut found = Vec::new();
        for type_ in types {
            local_variables(type_, &mut found);
        }
        if !self.txn.lctx.is_empty() {
            let registry = self
                .registry_cache
                .read_with_scopes(&self.txn.env, &self.source_scope.instance_scopes)
                .map_err(registry_error)?;
            let locals = self.txn.lctx.clone();
            for local in locals.decls() {
                if self.is_matrix_hypothesis(local)
                    || self.excluded_local_instances.contains(&local.id)
                {
                    continue;
                }
                if self.may_be_local_instance(local, &registry)? && !found.contains(&local.id) {
                    found.push(local.id.clone());
                }
            }
        }
        let mut locals = Vec::new();
        let mut next = 0;
        while let Some(id) = found.get(next).cloned() {
            next += 1;
            let Some(local) = self.txn.lctx.find(&id).cloned() else {
                return Ok(None);
            };
            if found.len() > MAX_LOCALS
                || local.value.is_some()
                || self.is_matrix_hypothesis(&local)
                || self.excluded_local_instances.contains(&id)
            {
                return Ok(None);
            }
            let type_ = self.instantiate(&local.type_)?;
            if is_open(&type_) {
                return Ok(None);
            }
            local_variables(&type_, &mut found);
            locals.push((local.index, id, type_, local.binder_info));
        }
        locals.sort_by_key(|(index, ..)| *index);
        let ids: Vec<FVarId> = locals.iter().map(|(_, id, ..)| id.clone()).collect();
        let stand_ins: Vec<FVarId> = (0..ids.len()).map(stand_in).collect();
        let locals = locals
            .iter()
            .map(|(_, _, type_, info)| Ok((renamed(type_, &ids, &stand_ins)?, *info)))
            .collect::<Result<Vec<_>, NatDefinitionElabError>>()?;
        let types = types
            .iter()
            .map(|type_| renamed(type_, &ids, &stand_ins))
            .collect::<Result<Vec<_>, _>>()?;
        let named_levels = types
            .iter()
            .chain(locals.iter().map(|(type_, _)| type_))
            .any(Expr::has_level_param);
        let question = Question {
            asked: asked(&types),
            locals,
            level_params: if named_levels {
                self.level_params.clone()
            } else {
                Vec::new()
            },
            settings: Settings {
                instance_scopes: self.source_scope.instance_scopes.clone(),
                options: self.txn.options.clone(),
                transparency: self.tactic_transparency,
                synth_pending_depth: self.synth_pending_depth,
                synod_faithful: self.source_scope.synod_faithful,
                allow_unsafe: self.txn.allow_unsafe,
                quasi_pattern_approx: self.txn.quasi_pattern_approx,
                kernel: self.kernel,
            },
        };
        Ok(Some((question, ids)))
    }

    /// The answer to `question`, for the same heartbeats every time. `None` when working it out
    /// failed: the ordinary elaboration then says how.
    fn closed_answer(
        &mut self,
        question: Question,
    ) -> Result<Option<Answer>, NatDefinitionElabError> {
        if let Some((answer, heartbeats)) = question.kept(&self.txn.env) {
            let budget = &mut self.txn.budget;
            budget.heartbeats_consumed = budget.heartbeats_consumed.saturating_add(heartbeats);
            self.tick()?;
            return Ok(Some(answer));
        }
        let (environment, observations) = self.txn.env.observed();
        let mut context = question.context(self, environment);
        let before = self.txn.budget.heartbeats_consumed;
        let answer = question.work_out(&mut context);
        let after = context.txn.budget.heartbeats_consumed;
        let observations = observations.settled();
        self.txn.env.relies_on(&observations);
        self.txn.budget.heartbeats_consumed = after;
        self.tick()?;
        let Ok(answer) = answer else {
            return Ok(None);
        };
        question.keep(
            &self.txn.env,
            observations,
            answer.clone(),
            after.saturating_sub(before),
        );
        Ok(Some(answer))
    }

    /// `function left right` where the types of the operands settle it.
    pub(super) fn closed_operator_application(
        &mut self,
        function: &Typed,
        left: &Typed,
        right: &Typed,
    ) -> Result<Option<Typed>, NatDefinitionElabError> {
        let ExprNode::Const { name, levels } = function.value.node() else {
            return Ok(None);
        };
        let undetermined = levels.iter().all(|level| {
            matches!(level.view(), LevelView::MVar(id) if !self.txn.universes.is_assigned(id))
        });
        // A private recursive reference is not the constant of that name.
        if !undetermined || !self.txn.env.contains(name) {
            return Ok(None);
        }
        let types = [
            self.instantiate(&left.type_)?,
            self.instantiate(&right.type_)?,
        ];
        let Some((question, locals)) =
            self.closed_question(&[&types[0], &types[1]], |types| Asked::Application {
                function: name.clone(),
                left: types[0].clone(),
                right: types[1].clone(),
            })?
        else {
            return Ok(None);
        };
        let Some(Answer::Applied { function, type_ }) = self.closed_answer(question)? else {
            return Ok(None);
        };
        let stand_ins: Vec<FVarId> = (0..locals.len()).map(stand_in).collect();
        let mut value = renamed(&function, &stand_ins, &locals)?;
        for operand in [left, right] {
            let operand = self.lower_matrix_call(&operand.value)?;
            value = Expr::app(value, self.lower_well_founded_call(&operand)?);
        }
        Ok(Some(Typed {
            value,
            type_: renamed(&type_, &stand_ins, &locals)?,
        }))
    }

    /// [`Context::has_homogeneous_instance`] for a known type.
    pub(super) fn closed_homogeneous_instance(
        &mut self,
        class: &Name,
        type_: &Expr,
    ) -> Result<Option<bool>, NatDefinitionElabError> {
        let type_ = self.instantiate(type_)?;
        let question = self.closed_question(&[&type_], |types| Asked::Homogeneous {
            class: class.clone(),
            type_: types[0].clone(),
        })?;
        let Some((question, _)) = question else {
            return Ok(None);
        };
        Ok(match self.closed_answer(question)? {
            Some(Answer::Exists(found)) => Some(found),
            _ => None,
        })
    }
}
