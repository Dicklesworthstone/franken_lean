//! Goals that wait for their caller.
//!
//! Elaboration asks for every open instance goal again after each part of a term, because the
//! part may have decided an input of one. Mostly it decided something else: the `OfNat ?α 0` of a
//! numeral stays open until the expression around it is known. What a search answers depends on
//! what it can see alone, so a goal that was found waiting is not searched again while it would
//! see the same.
use super::*;
use crate::mvar::MetavarDecl;
use crate::shared_table::SharedTable;
use std::sync::Arc;

/// A goal that mentions more unknowns than this is searched each time.
const MAX_HOLES: usize = 16;

/// An unknown as it is declared, and its type with everything solved so far put in.
#[derive(Clone, PartialEq)]
struct Open {
    id: MVarId,
    declaration: MetavarDecl,
    type_: Expr,
}

/// What the search for one goal can see, apart from the snapshot it runs in.
#[derive(Clone, PartialEq)]
pub(super) struct Seen {
    goal: Open,
    /// The unknowns that the goal mentions, or the type of another one does, by name.
    holes: Vec<Open>,
    quasi_pattern_approx: bool,
    allow_unsafe: bool,
}

/// The goals found waiting in one snapshot. A copy shares them.
#[derive(Clone, Default)]
pub(in crate::source) struct WaitingGoals {
    snapshot: Option<Arc<SynthCacheSnapshot>>,
    goals: SharedTable<MVarId, Arc<Seen>>,
}

impl Context {
    fn open(&mut self, id: &MVarId) -> Result<Open, NatDefinitionElabError> {
        let declaration = self
            .txn
            .mvars
            .get_decl(id)
            .cloned()
            .ok_or_else(|| failure(SourceInferenceError::Scope))?;
        Ok(Open {
            id: id.clone(),
            type_: self.instantiate(&declaration.type_)?,
            declaration,
        })
    }

    /// What a search for `id` can see now. `None` if the goal has no unknowns to wait for, or if
    /// more takes part in the search than is written down here.
    pub(super) fn seen_by_search(
        &mut self,
        id: &MVarId,
    ) -> Result<Option<Seen>, NatDefinitionElabError> {
        if self.source_scope.trace_sink.is_some()
            || !self.txn.constraints.is_empty()
            || self.txn.mvars.restricts_assignments()
            || self.txn.universes.restricts_assignments()
        {
            return Ok(None);
        }
        let goal = self.open(id)?;
        if !goal.type_.has_expr_mvar() && !goal.type_.has_level_mvar() {
            return Ok(None);
        }
        let mut known = HashSet::from([id.clone()]);
        let mut holes: Vec<Open> = Vec::new();
        let mut pending = vec![goal.type_.clone()];
        while let Some(type_) = pending.pop() {
            for hole in self.txn.mvars.collect_mvars(&type_) {
                if !known.insert(hole.clone()) {
                    continue;
                }
                if holes.len() == MAX_HOLES {
                    return Ok(None);
                }
                let hole = self.open(&hole)?;
                pending.push(hole.type_.clone());
                holes.push(hole);
            }
        }
        holes.sort_unstable_by(|a, b| a.id.0.cmp(&b.id.0));
        Ok(Some(Seen {
            goal,
            holes,
            quasi_pattern_approx: self.txn.quasi_pattern_approx,
            allow_unsafe: self.txn.allow_unsafe,
        }))
    }

    /// Whether a search that saw exactly this found the goal waiting.
    pub(super) fn still_waits(&self, seen: &Seen) -> bool {
        self.waiting_goals
            .goals
            .get(&seen.goal.id)
            .is_some_and(|earlier| **earlier == *seen)
            && self
                .waiting_goals
                .snapshot
                .as_ref()
                .is_some_and(|snapshot| self.synth_snapshot_is_current(snapshot))
    }

    /// Remember a goal that was found waiting. Which locals can serve as instances depends on more
    /// of the elaborator's state, so a goal with any local that could is searched each time, and
    /// so is one with a local that is itself not fully known.
    pub(super) fn note_waiting(
        &mut self,
        seen: Seen,
        registry: &InstanceRegistry,
    ) -> Result<(), NatDefinitionElabError> {
        for local in seen.goal.declaration.lctx.decls() {
            // The type as it was declared can still name unknowns that are solved by now.
            let mut known = local.clone();
            known.type_ = self.instantiate(&local.type_)?;
            if let Some(value) = &mut known.value {
                *value = self.instantiate(value)?;
            }
            let open = |expr: &Expr| expr.has_expr_mvar() || expr.has_level_mvar();
            if open(&known.type_)
                || known.value.as_ref().is_some_and(open)
                || self.may_be_local_instance(&known, registry)?
            {
                return Ok(());
            }
        }
        let current = self
            .waiting_goals
            .snapshot
            .as_ref()
            .is_some_and(|snapshot| self.synth_snapshot_is_current(snapshot));
        if !current {
            self.waiting_goals = WaitingGoals {
                snapshot: Some(Arc::new(self.synth_snapshot())),
                goals: SharedTable::default(),
            };
        }
        self.waiting_goals
            .goals
            .insert(seen.goal.id.clone(), Arc::new(seen));
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::instances::{register_class, register_instance};
    use fln_core::level::Level;
    use fln_env::constants::{AxiomVal, ConstantVal};

    fn name(text: &str) -> Name {
        Name::from_components([text])
    }

    fn constant(text: &str) -> Expr {
        Expr::const_(name(text), Vec::new())
    }

    /// `Mark (Box of)`. A goal `Mark ?input` is left open whatever the instances are; with the
    /// `Box` it depends on them whether the search needs the input.
    fn mark(of: Expr) -> Expr {
        Expr::app(constant("Mark"), Expr::app(constant("Box"), of))
    }

    fn axiom(env: &Environment, label: &str, type_: Expr) -> Environment {
        env.add_decl(ConstantInfo::Axiom(AxiomVal {
            base: ConstantVal {
                name: name(label),
                level_params: Vec::new(),
                type_,
            },
            is_unsafe: false,
        }))
        .unwrap()
    }

    /// `Mark : Type → Type` is a class whose one instance is `token : Mark (Box Token)`.
    fn world() -> Environment {
        let type_ = || Expr::sort(Level::one());
        let mut env = axiom(&Environment::new(), "Token", type_());
        let class = Expr::forall_e(name("A"), type_(), type_(), BinderInfo::Default);
        env = axiom(&env, "Box", class.clone());
        env = axiom(&env, "Mark", class);
        env = register_class(&env, &name("Mark")).unwrap();
        env = axiom(&env, "token", mark(constant("Token")));
        register_instance(&env, &name("token"), 1000).unwrap()
    }

    /// The same with `any : (A : Type) → Mark (Box A)`, which fits whatever the input is. Its
    /// priority puts it first: at equal ones `token` is tried before it, and needs the input.
    fn wider(env: &Environment) -> Environment {
        let type_ = Expr::sort(Level::one());
        let any = Expr::forall_e(
            name("A"),
            type_,
            mark(Expr::bvar(0).unwrap()),
            BinderInfo::Default,
        );
        register_instance(&axiom(env, "any", any), &name("any"), 2000).unwrap()
    }

    fn id(hole: &Expr) -> MVarId {
        match hole.node() {
            ExprNode::MVar { id } => id.clone(),
            _ => unreachable!("a new hole"),
        }
    }

    /// An open `Mark (Box ?input)`, asked for once.
    fn waiting(env: &Environment) -> (Context, MVarId, MVarId) {
        let mut context = Context::new(env, Budget::for_stack_bytes(2 * 1024 * 1024));
        let input = context.hole(Expr::sort(Level::one())).unwrap();
        let goal = context.instance_hole(mark(input.clone())).unwrap();
        context.resolve_instances(false).unwrap();
        assert!(!context.txn.mvars.is_assigned(&id(&goal)));
        assert_eq!(context.waiting_goals.goals.len(), 1);
        (context, id(&goal), id(&input))
    }

    /// Ask again, and require the answer of a context that remembers no waiting goal.
    fn ask_again(context: &mut Context, goal: &MVarId) -> Option<Expr> {
        let mut forgetful = context.clone();
        forgetful.waiting_goals = WaitingGoals::default();
        forgetful.resolve_instances(false).unwrap();
        context.resolve_instances(false).unwrap();
        let answer = context.txn.mvars.get_assigned_expr(goal).cloned();
        assert_eq!(
            forgetful.txn.mvars.get_assigned_expr(goal),
            answer.as_ref(),
            "a search that remembers nothing answers otherwise"
        );
        answer
    }

    fn cost(context: &mut Context) -> u64 {
        let before = context.txn.budget.heartbeats_consumed;
        context.resolve_instances(false).unwrap();
        context.txn.budget.heartbeats_consumed - before
    }

    #[test]
    fn a_waiting_goal_is_not_searched_again_until_its_input_is_known() {
        let env = world();
        let (mut context, goal, input) = waiting(&env);
        let again = cost(&mut context);
        let mut forgetful = context.clone();
        forgetful.waiting_goals = WaitingGoals::default();
        let searched = cost(&mut forgetful);
        assert!(again < searched, "{again} and {searched} heartbeats");
        assert!(!context.txn.mvars.is_assigned(&goal));

        context
            .txn
            .assign_mvar(
                input,
                constant("Token"),
                AssignmentJustification::SyntheticHole,
            )
            .unwrap();
        assert_eq!(ask_again(&mut context, &goal), Some(constant("token")));
    }

    #[test]
    fn a_waiting_goal_is_searched_again_in_another_environment() {
        let env = world();
        let (mut context, goal, input) = waiting(&env);
        assert_eq!(ask_again(&mut context, &goal), None);
        context.txn.env = wider(&env);
        let any = Expr::app(constant("any"), Expr::mvar(input));
        assert_eq!(ask_again(&mut context, &goal), Some(any));
    }

    #[test]
    fn a_goal_that_gained_a_local_is_searched_again() {
        let env = world();
        let mut context = Context::new(&env, Budget::for_stack_bytes(2 * 1024 * 1024));
        // As in a header, where a binder's type is stored before all of it is known.
        let token = context.hole(Expr::sort(Level::one())).unwrap();
        let anchor = FVarId(name("anchor"));
        context.txn.lctx.add_param(
            anchor.clone(),
            name("anchor"),
            token.clone(),
            BinderInfo::Default,
        );
        context
            .txn
            .assign_mvar(
                id(&token),
                constant("Token"),
                AssignmentJustification::SyntheticHole,
            )
            .unwrap();
        let input = context.hole(Expr::sort(Level::one())).unwrap();
        let goal = context.instance_hole(mark(input.clone())).unwrap();
        context.resolve_instances(false).unwrap();
        assert_eq!(context.waiting_goals.goals.len(), 1);

        let mut locals = LocalContext::new();
        let given = locals
            .add_param(
                FVarId(name("given")),
                name("given"),
                mark(input),
                BinderInfo::InstImplicit,
            )
            .clone();
        assert!(
            context
                .txn
                .mvars
                .insert_local_before(&id(&goal), &anchor, &given)
                .unwrap()
        );
        assert_eq!(
            ask_again(&mut context, &id(&goal)),
            Some(Expr::fvar(given.id))
        );
    }
}
