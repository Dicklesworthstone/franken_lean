//! The pin postpones a callee whose type is still a metavariable application,
//! and expected-type notation whose constructor, structure or namespace is unknown
//! (`Elab/App.lean`, `Elab/BuiltinNotation.lean`, `Elab/StructInst.lean`). The
//! containing argument is retried on the ordinary term worklist after later
//! arguments constrain its expected type. No function or constructor is guessed.
//!
//! Rolling back the whole argument avoids keeping its newly opened lambda
//! locals in a hole that the surrounding lambda has already closed. Pending
//! arguments only resume in their original lexical context. A scope cannot
//! close over unresolved work, and failed resumed work remains a declaration
//! diagnostic unless its owning transaction is rolled back.
use super::*;

#[derive(Clone)]
pub(in crate::source) struct Blocker {
    pub id: MVarId,
    pub problem: NatDefinitionElabError,
}

#[derive(Clone)]
pub(in crate::source) struct Argument<'a> {
    pub syntax: &'a Syntax,
    pub expected: Expr,
    waiting: Expr,
    waiting_blocker: Expr,
    blocker: Blocker,
    lctx: LocalContext,
    private_world: bool,
    options: KVMap,
    source_scope: OnWrite<SourceScope>,
    hole: Expr,
}

#[derive(Clone, Default)]
pub(in crate::source) struct Queue<'a> {
    arguments: Vec<Argument<'a>>,
}

impl<'a> Queue<'a> {
    pub fn is_empty(&self) -> bool {
        self.arguments.is_empty()
    }

    pub fn has_current_scope(&self, context: &mut Context) -> Result<bool, NatDefinitionElabError> {
        for argument in &self.arguments {
            context.tick()?;
            if argument.lctx == context.txn.lctx
                && argument.private_world == context.private_auxiliary_declarations
            {
                return Ok(true);
            }
        }
        Ok(false)
    }

    pub fn take_ready(
        &mut self,
        context: &mut Context,
    ) -> Result<Option<Argument<'a>>, NatDefinitionElabError> {
        for index in 0..self.arguments.len() {
            context.tick()?;
            let argument = &self.arguments[index];
            if argument.lctx == context.txn.lctx
                && argument.private_world == context.private_auxiliary_declarations
                && (context.instantiate(&argument.expected)? != argument.waiting
                    || context.instantiate(&Expr::mvar(argument.blocker.id.clone()))?
                        != argument.waiting_blocker)
            {
                return Ok(Some(self.arguments.remove(index)));
            }
        }
        Ok(None)
    }

    pub fn scope_blockers(
        &self,
        context: &mut Context,
    ) -> Result<Vec<Blocker>, NatDefinitionElabError> {
        let mut blockers = Vec::new();
        for argument in &self.arguments {
            context.tick()?;
            if argument.lctx == context.txn.lctx
                && argument.private_world == context.private_auxiliary_declarations
                && let Some(blocker) = context
                    .application_type_unavailable(&Expr::mvar(argument.blocker.id.clone()))?
            {
                blockers.push(Blocker {
                    id: blocker,
                    problem: argument.blocker.problem.clone(),
                });
            }
        }
        Ok(blockers)
    }

    fn handoff_expected_notation(
        context: &mut Context,
        argument: &Argument<'a>,
    ) -> Result<bool, NatDefinitionElabError> {
        let ExprNode::MVar { id: hole_id } = argument.hole.node() else {
            return Ok(false);
        };
        let saved_lctx = std::mem::replace(&mut context.txn.lctx, argument.lctx.clone());
        let saved_options = std::mem::replace(&mut context.txn.options, argument.options.clone());
        let saved_scope =
            std::mem::replace(&mut *context.source_scope, (*argument.source_scope).clone());
        let result = (|| {
            let Some(postponed) = context.postpone_expected_notation(
                argument.syntax,
                Some(&argument.expected),
                true,
                &argument.blocker.problem,
            )?
            else {
                return Ok(false);
            };
            context
                .txn
                .assign_mvar(
                    hole_id.clone(),
                    postponed.value,
                    AssignmentJustification::SyntheticHole,
                )
                .map_err(|error| {
                    failure(SourceInferenceError::Unification(Box::new(
                        UnificationError::Metavariable(error),
                    )))
                })?;
            Ok(true)
        })();
        context.txn.lctx = saved_lctx;
        context.txn.options = saved_options;
        *context.source_scope = saved_scope;
        result
    }

    pub fn close_scope(&mut self, context: &mut Context) -> Result<(), NatDefinitionElabError> {
        let mut index = 0;
        while index < self.arguments.len() {
            context.tick()?;
            if self.arguments[index].lctx == context.txn.lctx
                && self.arguments[index].private_world == context.private_auxiliary_declarations
            {
                let argument = self.arguments.remove(index);
                if !Self::handoff_expected_notation(context, &argument)? {
                    context
                        .postponed_application_errors
                        .push(argument.blocker.problem);
                }
            } else {
                index += 1;
            }
        }
        Ok(())
    }

    pub fn finish(&mut self, context: &mut Context) -> Result<(), NatDefinitionElabError> {
        while let Some(argument) = self.arguments.pop() {
            context.tick()?;
            if !Self::handoff_expected_notation(context, &argument)? {
                if context.allow_binder_postpone
                    && let Some(blocker) = context
                        .application_type_unavailable(&Expr::mvar(argument.blocker.id.clone()))?
                {
                    context.binder_suspension = Some(blocker);
                    return Err(argument.blocker.problem);
                }
                context
                    .postponed_application_errors
                    .push(argument.blocker.problem);
            }
        }
        Ok(())
    }
}

pub(in crate::source) struct Checkpoint<'a> {
    context: Box<Context>,
    queue: Queue<'a>,
    options: KVMap,
    source_scope: OnWrite<SourceScope>,
    pub syntax: &'a Syntax,
    pub expected: Expr,
    pub hole: Option<Expr>,
    pub tasks: usize,
    pub values: usize,
}

impl<'a> Checkpoint<'a> {
    pub fn argument(
        context: &mut Context,
        queue: &Queue<'a>,
        syntax: &'a Syntax,
        expected: Expr,
        tasks: usize,
        values: usize,
    ) -> Result<Option<Self>, NatDefinitionElabError> {
        let expected = context.instantiate(&expected)?;
        let mut has_open_mvar = expected.has_expr_mvar();
        if !has_open_mvar {
            let local_types: Vec<Expr> = context
                .txn
                .lctx
                .decls()
                .iter()
                .filter(|decl| decl.type_.has_expr_mvar())
                .map(|decl| decl.type_.clone())
                .collect();
            for ty in local_types {
                if context.instantiate(&ty)?.has_expr_mvar() {
                    has_open_mvar = true;
                    break;
                }
            }
        }
        if !has_open_mvar {
            return Ok(None);
        }
        Ok(Some(Self {
            context: Box::new(context.clone()),
            queue: queue.clone(),
            options: context.txn.options.clone(),
            source_scope: context.source_scope.clone(),
            syntax,
            expected,
            hole: None,
            tasks,
            values,
        }))
    }

    pub fn resume(
        context: &Context,
        queue: &Queue<'a>,
        argument: Argument<'a>,
        tasks: usize,
        values: usize,
    ) -> Self {
        Self {
            context: Box::new(context.clone()),
            queue: queue.clone(),
            options: argument.options,
            source_scope: argument.source_scope,
            syntax: argument.syntax,
            expected: argument.expected,
            hole: Some(argument.hole),
            tasks,
            values,
        }
    }

    /// A delayed argument keeps the options and lexical `open` scope at its
    /// source occurrence. The surrounding worklist may now be inside a
    /// different `set_option` or `open ... in` region.
    pub fn enter_options(&self, context: &mut Context) {
        context.txn.options = self.options.clone();
        context.source_scope = self.source_scope.clone();
    }

    pub fn finish_options(&self, context: &mut Context) {
        context.txn.options = self.context.txn.options.clone();
        context.source_scope = self.context.source_scope.clone();
    }

    pub fn restore(&self, context: &mut Context, queue: &mut Queue<'a>) {
        let spent = context.txn.budget.heartbeats_consumed;
        *context = (*self.context).clone();
        context.txn.budget.heartbeats_consumed = spent;
        *queue = self.queue.clone();
    }

    /// Move a suspended nested argument outward only by replaying an entire
    /// containing argument. Its snapshot must precede the closing lexical
    /// scope, and its expected type must own the unresolved dependency.
    /// Current assignments may alias a saved ?A to an inner ?B. Return the
    /// saved owner ?A, never an inner identity that rollback would discard.
    pub fn outer_blocker(
        &self,
        context: &mut Context,
        blockers: &[Blocker],
    ) -> Result<Option<Blocker>, NatDefinitionElabError> {
        let saved = &self.context.txn.lctx;
        if saved.len() >= context.txn.lctx.len() {
            return Ok(None);
        }
        self.owned_blocker(context, blockers)
    }

    /// Suspension belongs to the nearest argument whose saved expected type
    /// owns the unavailable dependency. Finding that owner before unwinding
    /// also keeps an inner tactic alternative from treating suspension as a
    /// failure and choosing a different term prematurely.
    pub fn owned_blocker(
        &self,
        context: &mut Context,
        blockers: &[Blocker],
    ) -> Result<Option<Blocker>, NatDefinitionElabError> {
        let saved = &self.context.txn.lctx;
        if saved.len() > context.txn.lctx.len() {
            return Ok(None);
        }
        for index in 0..saved.len() {
            context.tick()?;
            if saved.decls()[index] != context.txn.lctx.decls()[index] {
                return Ok(None);
            }
        }
        context.tick()?;
        let expected = self
            .context
            .txn
            .instantiate_expr(&self.expected)
            .map_err(|error| failure(SourceInferenceError::Universe(error)))?;
        let mut owner_set = self.context.txn.mvars.collect_mvars(&expected);
        for decl in saved.decls() {
            if decl.type_.has_expr_mvar() {
                let ty = self
                    .context
                    .txn
                    .instantiate_expr(&decl.type_)
                    .map_err(|error| failure(SourceInferenceError::Universe(error)))?;
                owner_set.extend(self.context.txn.mvars.collect_mvars(&ty));
            }
        }
        let mut owners: Vec<_> = owner_set.into_iter().collect();
        owners.sort_by(|left, right| left.0.cmp(&right.0));
        for owner in owners {
            let current = context.instantiate(&Expr::mvar(owner.clone()))?;
            let dependencies = context.txn.mvars.collect_mvars(&current);
            for blocker in blockers {
                context.tick()?;
                if dependencies.contains(&blocker.id) {
                    return Ok(Some(Blocker {
                        id: owner,
                        problem: blocker.problem.clone(),
                    }));
                }
            }
        }
        Ok(None)
    }

    pub fn postpone(
        &self,
        context: &mut Context,
        queue: &mut Queue<'a>,
        blocker: &MVarId,
        problem: &NatDefinitionElabError,
    ) -> Result<Option<Typed>, NatDefinitionElabError> {
        let expected = context.instantiate(&self.expected)?;
        // An unrelated inner argument's result hole cannot unblock this
        // callee. Continue unwinding to the argument whose expected type or
        // ambient local context (e.g. an auto-bound implicit `f : ?Tf`)
        // actually owns the unavailable carrier.
        let mut owned = context.txn.mvars.collect_mvars(&expected).contains(blocker);
        if !owned {
            let local_types: Vec<Expr> = context
                .txn
                .lctx
                .decls()
                .iter()
                .filter(|decl| decl.type_.has_expr_mvar())
                .map(|decl| decl.type_.clone())
                .collect();
            for ty in local_types {
                let ty = context.instantiate(&ty)?;
                if context.txn.mvars.collect_mvars(&ty).contains(blocker) {
                    owned = true;
                    break;
                }
            }
        }
        if !owned {
            return Ok(None);
        }
        let hole = match &self.hole {
            Some(hole) => hole.clone(),
            None => {
                // This term is owned by the postponed elaborator, not ordinary
                // inference. In particular, a failed replay logs a declaration
                // error; `exact` must not abort on an unassigned natural hole
                // and let `first` erase that error by selecting another branch.
                // The pin uses the same kind in `postponeElabTermCore`.
                let name = context.fresh_name()?;
                let id = MVarId(name.clone());
                context.txn.mvars.declare(
                    id.clone(),
                    name,
                    expected.clone(),
                    context.txn.lctx.clone(),
                    MetavarKind::SyntheticOpaque,
                    0,
                    None,
                );
                Expr::mvar(id)
            }
        };
        let waiting_blocker = context.instantiate(&Expr::mvar(blocker.clone()))?;
        queue.arguments.push(Argument {
            syntax: self.syntax,
            expected: expected.clone(),
            waiting: expected.clone(),
            waiting_blocker,
            blocker: Blocker {
                id: blocker.clone(),
                problem: problem.clone(),
            },
            lctx: context.txn.lctx.clone(),
            private_world: context.private_auxiliary_declarations,
            options: self.options.clone(),
            source_scope: self.source_scope.clone(),
            hole: hole.clone(),
        });
        Ok(Some(Typed {
            value: hole,
            type_: expected,
        }))
    }
}

impl Context {
    pub(in crate::source) fn notation_type_unavailable(
        &mut self,
        problem: &NatDefinitionElabError,
        expected: Option<&Expr>,
    ) -> Result<Option<MVarId>, NatDefinitionElabError> {
        let Some(expected) = expected else {
            return Ok(None);
        };
        match problem {
            NatDefinitionElabError::Inference(SourceInferenceError::AnonymousCtor(
                anonymous_ctor::AnonymousCtorError::ExpectedTypeUnknown,
            )) => self.application_type_unavailable(expected),
            NatDefinitionElabError::Inference(SourceInferenceError::RecordTerm(
                record_terms::RecordTermError::ExpectedRecordType,
            )) => self.application_type_unavailable(expected),
            NatDefinitionElabError::Inference(SourceInferenceError::DottedIdent(
                dotted_ident::DottedIdentError::ExpectedTypeUnknown { .. }
                | dotted_ident::DottedIdentError::NotConstantHeaded { .. },
            )) => {
                // `resolveDottedIdentFn` also waits for a metavariable at the
                // result head of an expected function type (`withForallBody`).
                let expected = self.instantiate(expected)?;
                let result = self.dotted_result_type(&expected)?;
                Ok(match operators::spine(&result).0.node() {
                    ExprNode::MVar { id } => Some(id.clone()),
                    _ => None,
                })
            }
            _ => Ok(None),
        }
    }

    pub(in crate::source) fn application_type_unavailable(
        &mut self,
        type_: &Expr,
    ) -> Result<Option<MVarId>, NatDefinitionElabError> {
        let mut head = self.whnf(type_)?;
        while let ExprNode::App { f, .. } = head.node() {
            self.tick()?;
            head = f.clone();
        }
        Ok(match head.node() {
            ExprNode::MVar { id } => Some(id.clone()),
            _ => None,
        })
    }
}
