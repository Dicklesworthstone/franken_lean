//! Heap-driven, scope-indexed reduction. Proofs and instance arguments are not
//! visited; binder bodies are opened with fresh private locals before inference
//! or rewriting. Cache keys include that scope, and retain their input Expr so
//! allocator reuse cannot alias an earlier key.
use super::*;
mod eta;

#[derive(Clone)]
enum Child {
    Visit(Expr, usize),
    Keep(Expr),
}

enum Task {
    Visit(Expr, usize),
    Rebuild(Expr, usize, Vec<Child>),
    OpenBinder(Expr, usize, Expr),
    OpenLet(Expr, usize, Expr, Expr),
    CloseLet {
        original: Expr,
        scope: usize,
        domain: Expr,
        value: Expr,
        id: FVarId,
        body: Expr,
        body_scope: usize,
    },
    CloseBinder {
        original: Expr,
        scope: usize,
        domain: Expr,
        id: FVarId,
        body: Expr,
        body_scope: usize,
    },
    Link(Expr, usize, Expr),
}

type Cache = HashMap<(usize, usize), (Expr, Expr)>;

fn cached(cache: &Cache, term: &Expr, scope: usize) -> Expr {
    cache[&(scope, term.allocation_identity())].1.clone()
}
fn remember(cache: &mut Cache, original: Expr, scope: usize, value: Expr) {
    cache.insert((scope, original.allocation_identity()), (original, value));
}

impl Context {
    pub(in crate::source::tactics::rewrite::simplify) fn dsimp_expression(
        &mut self,
        expression: &Expr,
        set: &DsimpSet<'_>,
    ) -> Result<Expr, NatDefinitionElabError> {
        self.dsimp_expression_with_caches(expression, set, None, None)
    }

    pub(in crate::source::tactics::rewrite::simplify) fn dsimp_expression_with_caches(
        &mut self,
        expression: &Expr,
        set: &DsimpSet<'_>,
        no_match: Option<&SimpNoMatchCache>,
        norm_clean: Option<&unfold::NormCleanCache>,
    ) -> Result<Expr, NatDefinitionElabError> {
        let mut trial = self.rewrite_trial();
        let saved = trial.txn.lctx.clone();
        let previous_reductions = trial.simp_reductions.replace(set.reductions);
        let result = trial.dsimp_walk(expression, set, no_match, norm_clean);
        trial.txn.lctx = saved;
        trial.simp_reductions = previous_reductions;
        self.charge_rewrite_trial(&trial);
        if matches!(
            &result,
            Err(NatDefinitionElabError::Inference(
                SourceInferenceError::ObservationComplete
            ))
        ) {
            self.inspection = trial.inspection.clone();
        }
        let result = result?;
        *self = trial;
        Ok(result)
    }

    fn dsimp_walk(
        &mut self,
        expression: &Expr,
        set: &DsimpSet<'_>,
        no_match: Option<&SimpNoMatchCache>,
        norm_clean: Option<&unfold::NormCleanCache>,
    ) -> Result<Expr, NatDefinitionElabError> {
        let mut scopes = vec![self.txn.lctx.clone()];
        let mut work = vec![Task::Visit(expression.clone(), 0)];
        let mut done = Cache::new();
        let mut proj_cache: HashMap<Name, Option<crate::records::projection::ClassProjection>> =
            HashMap::new();
        let mut prop_cache: HashMap<(usize, usize), (Expr, bool)> = HashMap::new();
        let mut arg_skip_cache: HashMap<(Name, usize), Option<Vec<bool>>> = HashMap::new();
        while let Some(task) = work.pop() {
            self.tick()?;
            match task {
                Task::Visit(term, scope) => {
                    if done.contains_key(&(scope, term.allocation_identity())) {
                        continue;
                    }
                    self.txn.lctx = scopes[scope].clone();
                    if term.has_expr_mvar() || term.has_level_mvar() {
                        let instantiated = self.instantiate(&term)?;
                        if !self.rewrite_same(&term, &instantiated)? {
                            work.push(Task::Link(term, scope, instantiated.clone()));
                            work.push(Task::Visit(instantiated, scope));
                            continue;
                        }
                    }
                    if self.dsimp_may_be_proof(&term)
                        && let Some(type_) = self.known_type(&term)?
                        && self.dsimp_is_proposition_cached(&type_, scope, &mut prop_cache)?
                    {
                        remember(&mut done, term.clone(), scope, term);
                        continue;
                    }
                    if if set.indexed {
                        set.has_pre_rewrites
                    } else {
                        set.rewrites.iter().any(|(rule, _)| !rule.post())
                    } {
                        let next = self.dsimp_rewrite(&term, set, false)?;
                        if term.allocation_identity() != next.allocation_identity()
                            && !self.rewrite_same(&term, &next)?
                        {
                            self.dsimp_resume(&mut work, &mut done, term, scope, next)?;
                            continue;
                        }
                    }
                    if self.dsimp_literal(&term, set)? {
                        let skip_lit_rewrite = scope == 0
                            && !term.has_loose_bvars()
                            && !term.has_expr_mvar()
                            && !term.has_level_mvar()
                            && no_match.is_some_and(|nm| nm.contains(0, &term, false));
                        let next = if skip_lit_rewrite {
                            term.clone()
                        } else {
                            self.dsimp_rewrite(&term, set, true)?
                        };
                        self.dsimp_resume(&mut work, &mut done, term, scope, next)?;
                        continue;
                    }
                    match term.node() {
                        ExprNode::LetE {
                            decl_name,
                            type_,
                            value,
                            body,
                            non_dep,
                        } => {
                            // zeta/usedLetOnly: don't normalize an unused value
                            // (or its type) and charge work that cannot contribute.
                            if set.reductions.zeta && (!non_dep || set.reductions.zeta_have)
                                || set.reductions.zeta_unused && !body.has_loose_bvars()
                                || decl_name.is_anonymous()
                                    && !non_dep
                                    && matches!(body.node(), ExprNode::BVar { idx: 0 })
                            {
                                let next = self.substitute(body, value)?;
                                self.dsimp_resume(&mut work, &mut done, term, scope, next)?;
                            } else {
                                // A retained let still simplifies its type, value
                                // and body. Open the body with a private local so
                                // dependent inference never sees loose variables.
                                let domain = type_.clone();
                                let value = value.clone();
                                work.push(Task::OpenLet(
                                    term,
                                    scope,
                                    domain.clone(),
                                    value.clone(),
                                ));
                                work.push(Task::Visit(value, scope));
                                work.push(Task::Visit(domain, scope));
                            }
                        }
                        ExprNode::Lam { binder_type, .. }
                        | ExprNode::ForallE { binder_type, .. } => {
                            let domain = binder_type.clone();
                            work.push(Task::OpenBinder(term, scope, domain.clone()));
                            work.push(Task::Visit(domain, scope));
                        }
                        ExprNode::App { .. } => {
                            let (head, arguments) = self.dsimp_spine(&term)?;
                            let mut children = vec![Child::Visit(head.clone(), scope)];
                            let fast_skips = if let ExprNode::Const { name, .. } = head.node() {
                                if *name == Name::from_components(["Eq"])
                                    && arguments.len() == 3
                                    && self.dsimp_type_is_syntactic_non_prop(&arguments[0])
                                {
                                    Some(vec![false, false, false])
                                } else if (*name == Name::from_components(["ite"])
                                    || *name == Name::from_components(["dite"]))
                                    && arguments.len() == 5
                                    && self.dsimp_type_is_syntactic_non_prop(&arguments[0])
                                {
                                    Some(vec![false, false, true, false, false])
                                } else if *name == Name::from_components(["Bool", "rec"])
                                    && arguments.len() == 4
                                    && self.dsimp_motive_is_syntactic_non_prop(&arguments[0])
                                {
                                    Some(vec![false, false, false, false])
                                } else {
                                    let key = (name.clone(), arguments.len());
                                    if let Some(cached) = arg_skip_cache.get(&key) {
                                        cached.clone()
                                    } else {
                                        let computed =
                                            self.dsimp_const_arg_skip_mask(name, arguments.len());
                                        arg_skip_cache.insert(key, computed.clone());
                                        computed
                                    }
                                }
                            } else {
                                None
                            };
                            if let Some(skips) = fast_skips {
                                for (argument, skip) in arguments.into_iter().zip(skips) {
                                    self.tick()?;
                                    children.push(if skip {
                                        Child::Keep(argument)
                                    } else {
                                        Child::Visit(argument, scope)
                                    });
                                }
                            } else {
                                let mut type_ = self.known_type(&head)?;
                                for argument in arguments {
                                    self.tick()?;
                                    let signature = match type_ {
                                        Some(ref type_) => Some(self.whnf(type_)?),
                                        None => None,
                                    };
                                    let skip = match signature.as_ref().map(Expr::node) {
                                        Some(ExprNode::ForallE {
                                            binder_info: BinderInfo::InstImplicit,
                                            ..
                                        }) => true,
                                        Some(ExprNode::ForallE { binder_type, .. }) => self
                                            .dsimp_is_proposition_cached(
                                                binder_type,
                                                scope,
                                                &mut prop_cache,
                                            )?,
                                        _ => false,
                                    };
                                    type_ = match signature.as_ref().map(Expr::node) {
                                        Some(ExprNode::ForallE { body, .. }) => {
                                            Some(self.substitute(body, &argument)?)
                                        }
                                        _ => None,
                                    };
                                    children.push(if skip {
                                        Child::Keep(argument)
                                    } else {
                                        Child::Visit(argument, scope)
                                    });
                                }
                            }
                            self.dsimp_schedule_children(&mut work, term, scope, children);
                        }
                        ExprNode::MData { expr, .. } | ExprNode::Proj { expr, .. } => {
                            let child = expr.clone();
                            self.dsimp_schedule_children(
                                &mut work,
                                term,
                                scope,
                                vec![Child::Visit(child, scope)],
                            );
                        }
                        _ => {
                            let next = self.dsimp_post(
                                &term,
                                set,
                                &mut proj_cache,
                                scope,
                                no_match,
                                norm_clean,
                            )?;
                            self.dsimp_resume(&mut work, &mut done, term, scope, next)?;
                        }
                    }
                }
                Task::OpenLet(original, scope, domain, value) => {
                    self.txn.lctx = scopes[scope].clone();
                    let domain = cached(&done, &domain, scope);
                    let value = cached(&done, &value, scope);
                    let ExprNode::LetE { body, .. } = original.node() else {
                        unreachable!("only retained lets schedule opening")
                    };
                    let mut local = self.equality_local(domain.clone())?;
                    local.value = Some(value.clone());
                    eliminate::add_local(&mut self.txn.lctx, &local);
                    let body = self.substitute(body, &Expr::fvar(local.id.clone()))?;
                    let body_scope = scopes.len();
                    scopes.push(self.txn.lctx.clone());
                    work.push(Task::CloseLet {
                        original,
                        scope,
                        domain,
                        value,
                        id: local.id,
                        body: body.clone(),
                        body_scope,
                    });
                    work.push(Task::Visit(body, body_scope));
                }
                Task::CloseLet {
                    original,
                    scope,
                    domain,
                    value,
                    id,
                    body,
                    body_scope,
                } => {
                    self.txn.lctx = scopes[scope].clone();
                    let body = cached(&done, &body, body_scope)
                        .abstract_fvar(&id, 0)
                        .map_err(|_| failure(SourceInferenceError::Scope))?;
                    let ExprNode::LetE {
                        decl_name, non_dep, ..
                    } = original.node()
                    else {
                        unreachable!("only retained lets schedule closing")
                    };
                    let rebuilt = Expr::let_e(decl_name.clone(), domain, value, body, *non_dep);
                    let next = self.dsimp_post(
                        &rebuilt,
                        set,
                        &mut proj_cache,
                        scope,
                        no_match,
                        norm_clean,
                    )?;
                    self.dsimp_resume_rebuilt(
                        &mut work, &mut done, original, scope, rebuilt, next,
                    )?;
                }
                Task::OpenBinder(original, scope, domain) => {
                    self.txn.lctx = scopes[scope].clone();
                    let domain = cached(&done, &domain, scope);
                    let body = match original.node() {
                        ExprNode::Lam { body, .. } | ExprNode::ForallE { body, .. } => body,
                        _ => unreachable!("only binders schedule opening"),
                    };
                    // A private name prevents the selected source rule's syntax
                    // from being captured by the binder currently being visited.
                    let mut local = self.equality_local(domain.clone())?;
                    local.binder_info = match original.node() {
                        ExprNode::Lam { binder_info, .. }
                        | ExprNode::ForallE { binder_info, .. } => *binder_info,
                        _ => unreachable!("only binders schedule opening"),
                    };
                    eliminate::add_local(&mut self.txn.lctx, &local);
                    let body = self.substitute(body, &Expr::fvar(local.id.clone()))?;
                    let body_scope = scopes.len();
                    scopes.push(self.txn.lctx.clone());
                    work.push(Task::CloseBinder {
                        original,
                        scope,
                        domain,
                        id: local.id,
                        body: body.clone(),
                        body_scope,
                    });
                    work.push(Task::Visit(body, body_scope));
                }
                Task::CloseBinder {
                    original,
                    scope,
                    domain,
                    id,
                    body,
                    body_scope,
                } => {
                    self.txn.lctx = scopes[scope].clone();
                    let body = cached(&done, &body, body_scope)
                        .abstract_fvar(&id, 0)
                        .map_err(|_| failure(SourceInferenceError::Scope))?;
                    let rebuilt = match original.node() {
                        ExprNode::Lam {
                            binder_name,
                            binder_info,
                            ..
                        } => Expr::lam(binder_name.clone(), domain, body, *binder_info),
                        ExprNode::ForallE {
                            binder_name,
                            binder_info,
                            ..
                        } => Expr::forall_e(binder_name.clone(), domain, body, *binder_info),
                        _ => unreachable!("only binders schedule closing"),
                    };
                    let next = self.dsimp_post(
                        &rebuilt,
                        set,
                        &mut proj_cache,
                        scope,
                        no_match,
                        norm_clean,
                    )?;
                    self.dsimp_resume_rebuilt(
                        &mut work, &mut done, original, scope, rebuilt, next,
                    )?;
                }
                Task::Rebuild(original, scope, children) => {
                    self.txn.lctx = scopes[scope].clone();
                    let mut values = Vec::with_capacity(children.len());
                    let mut any_changed = false;
                    for child in children {
                        match child {
                            Child::Visit(term, child_scope) => {
                                let resolved = cached(&done, &term, child_scope);
                                if resolved.allocation_identity() != term.allocation_identity() {
                                    any_changed = true;
                                }
                                values.push(resolved);
                            }
                            Child::Keep(term) => values.push(term),
                        }
                    }
                    let spine_clean = !any_changed
                        && match original.node() {
                            ExprNode::App { .. } => {
                                let mut cur = &original;
                                loop {
                                    match cur.node() {
                                        ExprNode::App { f, .. } => cur = f,
                                        ExprNode::MData { .. } => break false,
                                        _ => break true,
                                    }
                                }
                            }
                            _ => true,
                        };
                    let rebuilt = if spine_clean {
                        original.clone()
                    } else {
                        let mut iter = values.into_iter();
                        let first = iter.next().expect("a compound expression has a child");
                        match original.node() {
                            ExprNode::App { .. } => iter.fold(first, Expr::app),
                            ExprNode::MData { data, .. } => Expr::mdata(data.clone(), first),
                            ExprNode::Proj {
                                struct_name, idx, ..
                            } => Expr::proj(struct_name.clone(), *idx, first),
                            _ => unreachable!("only compound expressions schedule rebuilding"),
                        }
                    };
                    let next = self.dsimp_post(
                        &rebuilt,
                        set,
                        &mut proj_cache,
                        scope,
                        no_match,
                        norm_clean,
                    )?;
                    self.dsimp_resume_rebuilt(
                        &mut work, &mut done, original, scope, rebuilt, next,
                    )?;
                }
                Task::Link(original, scope, next) => {
                    let value = cached(&done, &next, scope);
                    remember(&mut done, original, scope, value);
                }
            }
        }
        Ok(cached(&done, expression, 0))
    }

    fn dsimp_is_proposition_cached(
        &mut self,
        type_: &Expr,
        scope: usize,
        cache: &mut HashMap<(usize, usize), (Expr, bool)>,
    ) -> Result<bool, NatDefinitionElabError> {
        if self.dsimp_type_is_syntactic_non_prop(type_) {
            return Ok(false);
        }
        let key = (scope, type_.allocation_identity());
        if let Some((_, answer)) = cache.get(&key) {
            return Ok(*answer);
        }
        let answer = self.dsimp_is_proposition(type_)?;
        cache.insert(key, (type_.clone(), answer));
        Ok(answer)
    }

    /// True when `type_` syntactically inhabits `Type u` (`u >= 1`), never `Prop`.
    fn dsimp_motive_is_syntactic_non_prop(&self, mut motive: &Expr) -> bool {
        while let ExprNode::Lam { body, .. } | ExprNode::MData { expr: body, .. } = motive.node() {
            motive = body;
        }
        self.dsimp_type_is_syntactic_non_prop(motive)
    }

    fn dsimp_peel_param_wrapper(mut expr: &Expr) -> &Expr {
        loop {
            match expr.node() {
                ExprNode::MData { expr: inner, .. } => expr = inner,
                ExprNode::App { f, a } => match f.node() {
                    ExprNode::Const { name, .. }
                        if *name == Name::from_components(["outParam"])
                            || *name == Name::from_components(["semiOutParam"]) =>
                    {
                        expr = a;
                    }
                    ExprNode::App { f: f2, a: ty } => match f2.node() {
                        ExprNode::Const { name, .. }
                            if *name == Name::from_components(["optParam"])
                                || *name == Name::from_components(["autoParam"]) =>
                        {
                            expr = ty;
                        }
                        _ => return expr,
                    },
                    _ => return expr,
                },
                _ => return expr,
            }
        }
    }

    pub(super) fn dsimp_type_is_syntactic_non_prop(&self, type_: &Expr) -> bool {
        let mut cursor = Self::dsimp_peel_param_wrapper(type_);
        loop {
            match cursor.node() {
                ExprNode::ForallE { body, .. } => cursor = Self::dsimp_peel_param_wrapper(body),
                ExprNode::Sort { .. } => return true,
                _ => break,
            }
        }
        let mut head = cursor;
        while let ExprNode::App { f, .. } = head.node() {
            head = Self::dsimp_peel_param_wrapper(f);
        }
        matches!(
            head.node(),
            ExprNode::Const { name, .. } if self.dsimp_const_is_non_prop_type(name)
        )
    }

    /// Fast conservative filter: returns `false` only when `term` is
    /// guaranteed not to inhabit a proposition (so `dsimp_walk` need not run
    /// full `known_type` inference to check proof-skipping).
    fn dsimp_may_be_proof(&self, term: &Expr) -> bool {
        match term.node() {
            ExprNode::Sort { .. } | ExprNode::ForallE { .. } | ExprNode::Lit { .. } => false,
            ExprNode::FVar { id } => !self
                .txn
                .lctx
                .find(id)
                .is_some_and(|local| self.dsimp_type_is_syntactic_non_prop(&local.type_)),
            ExprNode::Const { .. } | ExprNode::App { .. } => {
                let mut head = term;
                let mut args_rev = Vec::new();
                while let ExprNode::App { f, a } = head.node() {
                    args_rev.push(a);
                    head = f;
                }
                while let ExprNode::MData { expr, .. } = head.node() {
                    head = expr;
                }
                let arity = args_rev.len();
                let ExprNode::Const { name, .. } = head.node() else {
                    return true;
                };
                let Some(info) = self.txn.env.find(name) else {
                    return true;
                };
                match info {
                    ConstantInfo::Induct(_) => false,
                    ConstantInfo::Ctor(ctor) => !self.dsimp_const_is_non_prop_type(&ctor.induct),
                    ConstantInfo::Defn(_) | ConstantInfo::Axiom(_) | ConstantInfo::Opaque(_) => {
                        let mut result = Self::dsimp_peel_param_wrapper(&info.constant_val().type_);
                        let mut binder_non_prop_sort = Vec::new();
                        while let ExprNode::ForallE {
                            binder_type, body, ..
                        } = result.node()
                        {
                            let is_non_prop_sort = {
                                let mut dom = Self::dsimp_peel_param_wrapper(binder_type);
                                loop {
                                    match dom.node() {
                                        ExprNode::ForallE { body: inner, .. } => {
                                            dom = Self::dsimp_peel_param_wrapper(inner);
                                        }
                                        ExprNode::Sort { level } => break level.is_never_zero(),
                                        _ => break false,
                                    }
                                }
                            };
                            binder_non_prop_sort.push(is_non_prop_sort);
                            result = Self::dsimp_peel_param_wrapper(body);
                        }
                        let binders = binder_non_prop_sort.len();
                        if arity > binders {
                            return true;
                        }
                        match result.node() {
                            ExprNode::Sort { .. } => false,
                            _ => {
                                let mut rhead = result;
                                let mut result_has_args = false;
                                while let ExprNode::App { f, .. } = rhead.node() {
                                    result_has_args = true;
                                    rhead = Self::dsimp_peel_param_wrapper(f);
                                }
                                match rhead.node() {
                                    ExprNode::Const { name: rname, .. } => {
                                        !self.dsimp_const_is_non_prop_type(rname)
                                    }
                                    ExprNode::BVar { idx } => {
                                        let Some(pos) =
                                            usize::try_from(*idx).ok().and_then(|offset| {
                                                binders
                                                    .checked_sub(1)
                                                    .and_then(|last| last.checked_sub(offset))
                                            })
                                        else {
                                            return true;
                                        };
                                        if binder_non_prop_sort[pos] {
                                            false
                                        } else if !result_has_args && pos < arity {
                                            !self.dsimp_type_is_syntactic_non_prop(
                                                args_rev[arity - 1 - pos],
                                            )
                                        } else {
                                            true
                                        }
                                    }
                                    _ => true,
                                }
                            }
                        }
                    }
                    ConstantInfo::Rec(rec) => {
                        let motive_pos = rec.num_params as usize;
                        if rec.num_motives == 1 && arity > motive_pos {
                            !self.dsimp_motive_is_syntactic_non_prop(
                                args_rev[arity - 1 - motive_pos],
                            )
                        } else {
                            true
                        }
                    }
                    _ => true,
                }
            }
            _ => true,
        }
    }

    /// Syntactic Prop/non-Prop argument skip mask for a constant applied to
    /// `arity` arguments, avoiding `known_type`/`whnf`/`substitute` on common
    /// operators (`HAdd.hAdd`, `HMul.hMul`, `OfNat.ofNat`, `Poly.denote`,
    /// `BitVec.toNat`, `Eq`, `LE.le`, `LT.lt`, ...). Returns `None` whenever
    /// any binder's proposition status depends on argument instantiation or
    /// requires unfolding.
    fn dsimp_const_arg_skip_mask(&self, name: &Name, arity: usize) -> Option<Vec<bool>> {
        let info = self.txn.env.find(name)?;
        let mut cursor = Self::dsimp_peel_param_wrapper(&info.constant_val().type_);
        let mut binder_non_prop_sort: Vec<bool> = Vec::with_capacity(arity);
        let mut skips = Vec::with_capacity(arity);
        for _ in 0..arity {
            let ExprNode::ForallE {
                binder_type,
                body,
                binder_info,
                ..
            } = cursor.node()
            else {
                return None;
            };
            let is_non_prop_sort = {
                let mut dom = Self::dsimp_peel_param_wrapper(binder_type);
                loop {
                    match dom.node() {
                        ExprNode::ForallE { body: expr, .. } => {
                            dom = Self::dsimp_peel_param_wrapper(expr);
                        }
                        ExprNode::Sort { level } => break level.is_never_zero(),
                        _ => break false,
                    }
                }
            };
            let skip = if *binder_info == BinderInfo::InstImplicit {
                true
            } else if self.dsimp_type_is_syntactic_non_prop(binder_type) {
                false
            } else if self.dsimp_type_is_syntactic_prop(binder_type) {
                true
            } else {
                let mut head = Self::dsimp_peel_param_wrapper(binder_type);
                let mut inner_binders = 0usize;
                loop {
                    match head.node() {
                        ExprNode::ForallE { body: expr, .. } => {
                            inner_binders += 1;
                            head = Self::dsimp_peel_param_wrapper(expr);
                        }
                        ExprNode::App { f, .. } => head = Self::dsimp_peel_param_wrapper(f),
                        _ => break,
                    }
                }
                if let ExprNode::BVar { idx } = head.node()
                    && let Ok(raw_idx) = usize::try_from(*idx)
                    && let Some(offset) = raw_idx.checked_sub(inner_binders)
                    && let Some(pos) = binder_non_prop_sort
                        .len()
                        .checked_sub(1)
                        .and_then(|last| last.checked_sub(offset))
                    && binder_non_prop_sort[pos]
                {
                    false
                } else {
                    return None;
                }
            };
            skips.push(skip);
            binder_non_prop_sort.push(is_non_prop_sort);
            cursor = Self::dsimp_peel_param_wrapper(body);
        }
        Some(skips)
    }

    pub(in crate::source::tactics::rewrite) fn dsimp_type_is_syntactic_prop(
        &self,
        type_: &Expr,
    ) -> bool {
        let mut cursor = Self::dsimp_peel_param_wrapper(type_);
        while let ExprNode::ForallE { body: expr, .. } = cursor.node() {
            cursor = Self::dsimp_peel_param_wrapper(expr);
        }
        let mut head = cursor;
        let mut arg_count = 0usize;
        while let ExprNode::App { f, .. } = head.node() {
            arg_count += 1;
            head = Self::dsimp_peel_param_wrapper(f);
        }
        let ExprNode::Const { name, .. } = head.node() else {
            return false;
        };
        let Some(info) = self.txn.env.find(name) else {
            return false;
        };
        if !matches!(
            info,
            ConstantInfo::Induct(_)
                | ConstantInfo::Defn(_)
                | ConstantInfo::Axiom(_)
                | ConstantInfo::Opaque(_)
        ) {
            return false;
        }
        let mut sort = Self::dsimp_peel_param_wrapper(&info.constant_val().type_);
        let mut param_count = 0usize;
        while let ExprNode::ForallE { body, .. } = sort.node() {
            param_count += 1;
            sort = Self::dsimp_peel_param_wrapper(body);
        }
        arg_count == param_count
            && matches!(sort.node(), ExprNode::Sort { level } if level.is_always_zero())
    }

    fn dsimp_const_is_non_prop_type(&self, name: &Name) -> bool {
        let Some(info) = self.txn.env.find(name) else {
            return false;
        };
        if !matches!(
            info,
            ConstantInfo::Induct(_)
                | ConstantInfo::Defn(_)
                | ConstantInfo::Axiom(_)
                | ConstantInfo::Opaque(_)
        ) {
            return false;
        }
        let mut sort = Self::dsimp_peel_param_wrapper(&info.constant_val().type_);
        while let ExprNode::ForallE { body, .. } = sort.node() {
            sort = Self::dsimp_peel_param_wrapper(body);
        }
        matches!(sort.node(), ExprNode::Sort { level } if level.is_never_zero())
    }

    fn dsimp_schedule_children(
        &self,
        work: &mut Vec<Task>,
        original: Expr,
        scope: usize,
        children: Vec<Child>,
    ) {
        let visits: Vec<_> = children
            .iter()
            .filter_map(|child| match child {
                Child::Visit(term, scope) => Some((term.clone(), *scope)),
                Child::Keep(_) => None,
            })
            .collect();
        work.push(Task::Rebuild(original, scope, children));
        work.extend(
            visits
                .into_iter()
                .rev()
                .map(|(term, scope)| Task::Visit(term, scope)),
        );
    }

    fn dsimp_resume(
        &mut self,
        work: &mut Vec<Task>,
        done: &mut Cache,
        original: Expr,
        scope: usize,
        next: Expr,
    ) -> Result<(), NatDefinitionElabError> {
        if original.allocation_identity() == next.allocation_identity()
            || self.rewrite_same(&original, &next)?
        {
            remember(done, original.clone(), scope, original);
        } else {
            work.push(Task::Link(original, scope, next.clone()));
            work.push(Task::Visit(next, scope));
        }
        Ok(())
    }

    fn dsimp_resume_rebuilt(
        &mut self,
        work: &mut Vec<Task>,
        done: &mut Cache,
        original: Expr,
        scope: usize,
        rebuilt: Expr,
        next: Expr,
    ) -> Result<(), NatDefinitionElabError> {
        if rebuilt.allocation_identity() == next.allocation_identity()
            || self.rewrite_same(&rebuilt, &next)?
        {
            // All children are already normal. Don't revisit a rebuilt binder
            // merely because opening and closing it allocated a new Expr.
            let value = if original.allocation_identity() == next.allocation_identity()
                || self.rewrite_same(&original, &next)?
            {
                original.clone()
            } else {
                next
            };
            remember(done, original, scope, value);
            Ok(())
        } else {
            self.dsimp_resume(work, done, original, scope, next)
        }
    }

    fn dsimp_spine_ref(term: &Expr) -> (&Expr, Vec<&Expr>) {
        let mut head = term;
        let mut arguments = Vec::new();
        loop {
            match head.node() {
                ExprNode::App { f, a } => {
                    arguments.push(a);
                    head = f;
                }
                ExprNode::MData { expr, .. } => head = expr,
                _ => break,
            }
        }
        arguments.reverse();
        (head, arguments)
    }

    fn dsimp_literal(
        &mut self,
        term: &Expr,
        set: &DsimpSet<'_>,
    ) -> Result<bool, NatDefinitionElabError> {
        let mut head = term;
        let mut arity = 0usize;
        loop {
            match head.node() {
                ExprNode::App { f, .. } => {
                    arity += 1;
                    head = f;
                }
                ExprNode::MData { expr, .. } => head = expr,
                _ => break,
            }
        }
        if arity == 0 {
            return Ok(false);
        }
        let ExprNode::Const { name, .. } = head.node() else {
            return Ok(false);
        };
        let is_of_nat = arity >= 3 && *name == Name::from_components(["OfNat", "ofNat"]);
        let is_of_sci =
            arity == 5 && *name == Name::from_components(["OfScientific", "ofScientific"]);
        let is_char = arity == 1 && *name == Name::from_components(["Char", "ofNat"]);
        if !is_of_nat && !is_of_sci && !is_char {
            return Ok(false);
        }
        if set.unfolds(name) {
            return Ok(false);
        }
        let (_, args) = Self::dsimp_spine_ref(term);
        let raw = |e: &Expr| {
            matches!(
                e.node(),
                ExprNode::Lit {
                    literal: Literal::Nat(_)
                }
            )
        };
        Ok((is_of_nat && raw(args[1]))
            || (is_of_sci && raw(args[2]) && raw(args[4]))
            || (is_char && raw(args[0])))
    }

    fn dsimp_unfoldable(
        &mut self,
        definition: &fln_env::constants::DefinitionVal,
    ) -> Result<bool, NatDefinitionElabError> {
        self.tick()?;
        let table = crate::reducibility::table(&self.txn.env).map_err(|e| {
            failure(SourceInferenceError::Unification(Box::new(
                UnificationError::Reducibility(e),
            )))
        })?;
        Ok(definition.safety == DefinitionSafety::Safe
            && table.status(&definition.base.name)
                != crate::reducibility::Reducibility::Irreducible)
    }

    fn dsimp_post(
        &mut self,
        term: &Expr,
        set: &DsimpSet<'_>,
        proj_cache: &mut HashMap<Name, Option<crate::records::projection::ClassProjection>>,
        scope: usize,
        no_match: Option<&SimpNoMatchCache>,
        norm_clean: Option<&unfold::NormCleanCache>,
    ) -> Result<Expr, NatDefinitionElabError> {
        if let Some(policy) = &set.automatic {
            let next = self.simp_auto_unfold_head(term, policy)?;
            if term.allocation_identity() != next.allocation_identity()
                && !self.rewrite_same(term, &next)?
            {
                return Ok(next);
            }
        }
        let skip_post_rewrites = scope == 0
            && !term.has_loose_bvars()
            && !term.has_expr_mvar()
            && !term.has_level_mvar()
            && no_match.is_some_and(|nm| nm.contains(0, term, false));
        if !skip_post_rewrites {
            let rewritten = self.dsimp_rewrite(term, set, true)?;
            if term.allocation_identity() != rewritten.allocation_identity()
                && !self.rewrite_same(term, &rewritten)?
            {
                return Ok(rewritten);
            }
        }
        // The `dsimproc`s follow the theorems (`dpostDefault`, `Rewrite.lean:417-419`).
        if let Some(folded) = self.dsimp_procedure(term, set.procedures)? {
            return Ok(folded);
        }
        let mut head_ref = term;
        let mut has_args = false;
        loop {
            match head_ref.node() {
                ExprNode::App { f, .. } => {
                    has_args = true;
                    head_ref = f;
                }
                ExprNode::MData { expr, .. } => head_ref = expr,
                _ => break,
            }
        }
        // Check saturated heads, never the function part of a partial call.
        if let Some(selection) = set.selection_for(head_ref) {
            self.tick()?;
            match selection {
                Selection::Local(_, value) => {
                    let (_, arguments) = Self::dsimp_spine_ref(term);
                    return Ok(arguments
                        .into_iter()
                        .fold(value.clone(), |acc, arg| Expr::app(acc, arg.clone())));
                }
                Selection::Global(definition) => {
                    // `Simp.unfold?` chooses the auto branch instead of `toUnfold`, including
                    // explicit definitions. Reflexive theorem rules above remain available.
                    if set.automatic.is_none() && self.dsimp_unfoldable(definition)? {
                        let next =
                            self.unfold_simp_definition(term, definition, set.unfold_partial_app)?;
                        if term.allocation_identity() != next.allocation_identity()
                            && !self.rewrite_same(term, &next)?
                        {
                            return Ok(next);
                        }
                    }
                }
                Selection::Automatic(_) => unreachable!("automatic selection has its own slot"),
            }
        }
        if has_args && let ExprNode::Const { name, .. } = head_ref.node() {
            let projection = if let Some(cached) = proj_cache.get(name) {
                cached.clone()
            } else {
                let computed = if let Some(ConstantInfo::Defn(definition)) =
                    self.txn.env.find(name).cloned()
                {
                    let environment = self.txn.env.clone();
                    match crate::records::projection::generated_projection(
                        &environment,
                        &definition,
                        || self.tick(),
                    )? {
                        // The pin's `Simp.reduceProjFn?` reduces a class's projection only when
                        // selected for unfolding (handled above): `dsimp only` leaves `x + y`
                        // alone. Cache `None` for class projections so `instance_registry()` is
                        // queried once per head name.
                        Some(projection)
                            if !self.instance_registry()?.is_class(&projection.structure) =>
                        {
                            Some(projection)
                        }
                        _ => None,
                    }
                } else {
                    None
                };
                proj_cache.insert(name.clone(), computed.clone());
                computed
            };
            if let Some(projection) = projection {
                let (_, arguments) = Self::dsimp_spine_ref(term);
                if let Some(&receiver) = arguments.get(projection.parameters) {
                    let mut peeled_receiver = receiver;
                    while let ExprNode::MData { expr, .. } = peeled_receiver.node() {
                        peeled_receiver = expr;
                    }
                    if !matches!(
                        peeled_receiver.node(),
                        ExprNode::FVar { .. } | ExprNode::BVar { .. } | ExprNode::Sort { .. }
                    ) {
                        let environment = self.txn.env.clone();
                        let receiver = self.with_simp_reduction_config(|this| {
                            this.whnf_with_transparency(
                                receiver,
                                UnificationTransparency::Instances,
                                false,
                            )
                        })?;
                        let (receiver_head, mut receiver_args) = self.dsimp_spine(&receiver)?;
                        receiver_args.reverse();
                        if let Some(field) = crate::records::constructor_field(
                            &environment,
                            &projection.structure,
                            projection.index,
                            &receiver_head,
                            &receiver_args,
                        ) {
                            return Ok(arguments
                                .iter()
                                .skip(projection.parameters + 1)
                                .fold(field, |acc, arg| Expr::app(acc, (*arg).clone())));
                        }
                    }
                }
            }
        }
        // Record eta is a conversion rule, not a standalone dsimp reduction.
        // Keep constructor-of-projections syntax unless a selected theorem
        // rewrites it; eta remains available to reflexive-goal comparison.
        // The pin folds orphan raw numerals back into their source-level OfNat
        // spelling, unless that projection was explicitly selected for unfolding.
        // Keep raw fixture environments without numeric classes separate. In a
        // class environment independently check the constructed term: neither a
        // familiar instance name nor a changed dictionary establishes conversion.
        if matches!(
            term.node(),
            ExprNode::Lit {
                literal: Literal::Nat(_)
            }
        ) && !set.unfolds(&Name::from_components(["OfNat", "ofNat"]))
            && self
                .txn
                .env
                .contains(&Name::from_components(["OfNat", "ofNat"]))
            && self
                .txn
                .env
                .contains(&Name::from_components(["instOfNatNat"]))
        {
            let packed = app(
                Expr::const_(
                    Name::from_components(["OfNat", "ofNat"]),
                    vec![Level::zero()],
                ),
                [
                    nat_const(),
                    term.clone(),
                    Expr::app(
                        Expr::const_(Name::from_components(["instOfNatNat"]), Vec::new()),
                        term.clone(),
                    ),
                ],
            );
            if self.known_type(&packed)?.is_some() {
                let mut budget = UnificationBudget::new(self.kernel);
                budget.transparency = UnificationTransparency::Instances;
                budget.zeta_delta = false;
                if self.proof_types_match_with_budget(term, &packed, budget)? {
                    return Ok(packed);
                }
            }
        }
        if scope == 0
            && !term.has_loose_bvars()
            && !term.has_expr_mvar()
            && !term.has_level_mvar()
            && norm_clean.is_some_and(|clean| clean.contains(term, false))
        {
            return Ok(term.clone());
        }
        // Never use the ordinary/default transparency here: an unrelated
        // abbreviation or local let is not permission for global delta.
        self.simp_beta_zeta(term)
    }
}
