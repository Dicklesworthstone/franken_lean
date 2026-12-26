//! Native equality, propositional saturation, arithmetic and bounded E-matching for grind.
//!
//! Every merge, propagation and case split retains an ordinary proof term.
//! There is no arithmetic oracle or new axiom. Quantified facts instantiate
//! their original proofs; Nat/Int arithmetic replays the native solver's
//! certificates through the same admitted lemmas as omega. Other theories and
//! custom configurations remain outside this fragment.
//! Invalid parameters and witnessed failures are ordinary errors. An
//! incomplete search alone can never make `try grind` skip a possible proof.
use super::*;
use std::collections::{HashMap, HashSet, VecDeque};
mod counterexample;
mod equalities;
mod existentials;
mod quantifiers;
use equalities::Equalities;
use quantifiers::{PatternKind, Quantifiers};

type Error = NatDefinitionElabError;
const MAX_FACTS: usize = 256;
const MAX_SPLITS: usize = 9;

fn name(text: &str) -> Name {
    Name::from_components(text.split('.'))
}
fn constant(text: &str) -> Expr {
    Expr::const_(name(text), Vec::new())
}
fn apply<const N: usize>(head: Expr, args: [Expr; N]) -> Expr {
    args.into_iter().fold(head, Expr::app)
}
fn unsupported() -> Error {
    error(TacticError::UnsupportedTactic(parser_kind(&[
        "Tactic", "grind",
    ])))
}
fn invalid_parameter(message: impl Into<String>) -> Error {
    error(TacticError::InvalidGrindParameter(message.into()))
}
fn contains_lambda(expression: &Expr) -> bool {
    match expression.node() {
        ExprNode::Lam { .. } => return true,
        ExprNode::BVar { .. }
        | ExprNode::FVar { .. }
        | ExprNode::MVar { .. }
        | ExprNode::Sort { .. }
        | ExprNode::Const { .. }
        | ExprNode::Lit { .. } => return false,
        _ => {}
    }
    let mut stack = vec![expression];
    let mut seen = HashSet::new();
    while let Some(term) = stack.pop() {
        if !seen.insert(term.allocation_identity()) {
            continue;
        }
        match term.node() {
            ExprNode::Lam { .. } => return true,
            ExprNode::App { f, a } => stack.extend([f, a]),
            ExprNode::ForallE {
                binder_type, body, ..
            } => stack.extend([binder_type, body]),
            ExprNode::LetE {
                type_, value, body, ..
            } => stack.extend([type_, value, body]),
            ExprNode::MData { expr, .. } | ExprNode::Proj { expr, .. } => stack.push(expr),
            _ => {}
        }
    }
    false
}

fn eta_contract(expression: &Expr) -> Result<Option<Expr>, Error> {
    fn strip_mdata(mut expr: &Expr) -> &Expr {
        while let ExprNode::MData { expr: inner, .. } = expr.node() {
            expr = inner;
        }
        expr
    }
    let mut n = 0u32;
    let mut body = strip_mdata(expression);
    while let ExprNode::Lam {
        body: next_body, ..
    } = body.node()
    {
        n = n
            .checked_add(1)
            .ok_or_else(|| failure(SourceInferenceError::ResourceLimit))?;
        body = strip_mdata(next_body);
    }
    if n == 0 {
        return Ok(None);
    }
    let mut head = body;
    for expected in 0..n {
        let ExprNode::App { f, a } = head.node() else {
            return Ok(None);
        };
        if !matches!(strip_mdata(a).node(), ExprNode::BVar { idx } if *idx == expected) {
            return Ok(None);
        }
        head = strip_mdata(f);
    }
    for i in 0..n {
        if head.has_loose_bvar(i) {
            return Ok(None);
        }
    }
    let lowered = if head.loose_bvar_range() > n {
        let dummies = vec![Expr::sort(Level::zero()); n as usize];
        head.subst_loose(0, &dummies)
            .map_err(|_| failure(SourceInferenceError::ResourceLimit))?
    } else {
        head.clone()
    };
    Ok(Some(lowered))
}

fn beta_eta_reduce(
    context: &mut Context,
    expression: &Expr,
    depth: usize,
    budget: &mut usize,
    memo: &mut HashMap<Expr, Expr>,
) -> Result<Expr, Error> {
    context.tick()?;
    if depth >= 128 {
        return Err(failure(SourceInferenceError::ResourceLimit));
    }
    if let Some(cached) = memo.get(expression) {
        return Ok(cached.clone());
    }
    if !contains_lambda(expression) {
        return Ok(expression.clone());
    }
    let result = match expression.node() {
        ExprNode::App { f, a } => {
            let f = beta_eta_reduce(context, f, depth + 1, budget, memo)?;
            let a = beta_eta_reduce(context, a, depth + 1, budget, memo)?;
            let mut f_head = &f;
            while let ExprNode::MData { expr, .. } = f_head.node() {
                f_head = expr;
            }
            if let ExprNode::Lam { body, .. } = f_head.node() {
                *budget = budget
                    .checked_sub(1)
                    .ok_or_else(|| failure(SourceInferenceError::ResourceLimit))?;
                let reduced = body
                    .subst_loose(0, &[a])
                    .map_err(|_| failure(SourceInferenceError::ResourceLimit))?;
                beta_eta_reduce(context, &reduced, depth + 1, budget, memo)?
            } else {
                Expr::app(f, a)
            }
        }
        ExprNode::Lam {
            binder_name,
            binder_type,
            body,
            binder_info,
        } => {
            let binder_type = beta_eta_reduce(context, binder_type, depth + 1, budget, memo)?;
            let body = beta_eta_reduce(context, body, depth + 1, budget, memo)?;
            let rebuilt = Expr::lam(binder_name.clone(), binder_type, body, *binder_info);
            if let Some(contracted) = eta_contract(&rebuilt)? {
                *budget = budget
                    .checked_sub(1)
                    .ok_or_else(|| failure(SourceInferenceError::ResourceLimit))?;
                beta_eta_reduce(context, &contracted, depth + 1, budget, memo)?
            } else {
                rebuilt
            }
        }
        ExprNode::ForallE {
            binder_name,
            binder_type,
            body,
            binder_info,
        } => {
            let binder_type = beta_eta_reduce(context, binder_type, depth + 1, budget, memo)?;
            let body = beta_eta_reduce(context, body, depth + 1, budget, memo)?;
            Expr::forall_e(binder_name.clone(), binder_type, body, *binder_info)
        }
        ExprNode::LetE {
            decl_name,
            type_,
            value,
            body,
            non_dep,
        } => {
            let type_ = beta_eta_reduce(context, type_, depth + 1, budget, memo)?;
            let value = beta_eta_reduce(context, value, depth + 1, budget, memo)?;
            let body = beta_eta_reduce(context, body, depth + 1, budget, memo)?;
            Expr::let_e(decl_name.clone(), type_, value, body, *non_dep)
        }
        ExprNode::MData { data, expr } => {
            let expr = beta_eta_reduce(context, expr, depth + 1, budget, memo)?;
            Expr::mdata(data.clone(), expr)
        }
        ExprNode::Proj {
            struct_name,
            idx,
            expr,
        } => {
            let expr = beta_eta_reduce(context, expr, depth + 1, budget, memo)?;
            Expr::proj(struct_name.clone(), *idx, expr)
        }
        _ => expression.clone(),
    };
    memo.insert(expression.clone(), result.clone());
    Ok(result)
}

fn normalize(context: &mut Context, expression: &Expr) -> Result<Expr, Error> {
    let mut expression = context.instantiate(expression)?;
    if expression.has_expr_mvar() || expression.has_level_mvar() || expression.has_loose_bvars() {
        return Err(unsupported());
    }
    let mut beta_eta_budget = 256usize;
    loop {
        expression = context.whnf_with_transparency(
            &expression,
            UnificationTransparency::Abbreviations,
            true,
        )?;
        let mut memo = HashMap::new();
        let reduced = beta_eta_reduce(context, &expression, 0, &mut beta_eta_budget, &mut memo)?;
        if reduced != expression {
            expression = reduced;
            continue;
        }
        let mut head = &expression;
        let mut arguments = Vec::new();
        while let ExprNode::App { f, a } = head.node() {
            context.tick()?;
            arguments.push(a.clone());
            head = f;
        }
        let ExprNode::Const {
            name: head_name,
            levels,
        } = head.node()
        else {
            return Ok(expression);
        };
        if arguments.is_empty() || ![name("Not"), name("Ne")].contains(head_name) {
            return Ok(expression);
        }
        // Negation is an interpreted connective even though the pin's `Not`
        // declaration is semireducible. Unfold its actual admitted body only;
        // arbitrary user functions keep the abbreviation-only policy above.
        let Some(fln_env::constants::ConstantInfo::Defn(definition)) =
            context.txn.env.find(head_name).cloned()
        else {
            return Ok(expression);
        };
        if definition.safety != fln_env::constants::DefinitionSafety::Safe {
            return Ok(expression);
        }
        context.tick()?;
        let mut unfolded =
            context.instantiate_params(&definition.value, &definition.base.level_params, levels)?;
        for argument in arguments.into_iter().rev() {
            context.tick()?;
            unfolded = Expr::app(unfolded, argument);
        }
        if unfolded == expression {
            return Ok(expression);
        }
        expression = unfolded;
    }
}
fn convert(context: &mut Context, left: &Expr, right: &Expr) -> Result<bool, Error> {
    let mut budget = UnificationBudget::new(context.kernel);
    budget.transparency = UnificationTransparency::Abbreviations;
    budget.max_assignments = 0;
    budget.zeta_delta = true;
    context.proof_types_match_with_budget(left, right, budget)
}
fn is_prop(context: &mut Context, expression: &Expr) -> Result<bool, Error> {
    let Some(type_) = context.known_type(expression)? else {
        return Ok(false);
    };
    let type_ = normalize(context, &type_)?;
    Ok(matches!(type_.node(), ExprNode::Sort { level } if level.normalize_fixpoint().is_zero()))
}
fn binary(expression: &Expr, operator: &str) -> Option<(Expr, Expr)> {
    let ExprNode::App { f, a: right } = expression.node() else {
        return None;
    };
    let ExprNode::App { f: head, a: left } = f.node() else {
        return None;
    };
    matches!(head.node(), ExprNode::Const { name: n, .. } if *n == name(operator))
        .then(|| (left.clone(), right.clone()))
}
fn arrow(left: Expr, right: Expr) -> Expr {
    Expr::forall_e(Name::anonymous(), left, right, BinderInfo::Default)
}
fn lambda(domain: Expr, body: Expr) -> Expr {
    Expr::lam(Name::anonymous(), domain, body, BinderInfo::Default)
}
fn bound() -> Expr {
    Expr::bvar(0).expect("grind proof binder")
}
fn false_elim(target: Expr, proof: Expr) -> Expr {
    apply(
        Expr::const_(name("False.elim"), vec![Level::zero()]),
        [target, proof],
    )
}
fn restore(context: &mut Context, before: Context) {
    let spent = context.txn.budget.heartbeats_consumed;
    let aux_names = context.aux_names.take();
    // As at the enclosing tactic checkpoint, visited syntax remains an
    // editor use even when this branch fails. Keep the spent budget too.
    let references = context.references.take();
    *context = before;
    context.txn.budget.heartbeats_consumed = spent;
    context.aux_names = aux_names;
    context.references = references;
}

fn constructor_shape(context: &mut Context, value: &Expr) -> Result<Option<(Name, usize)>, Error> {
    let mut head = normalize(context, value)?;
    while let ExprNode::App { f, .. } = head.node() {
        context.tick()?;
        head = f.clone();
    }
    Ok(match head.node() {
        ExprNode::Const { name, .. } => match context.txn.env.find(name) {
            Some(fln_env::constants::ConstantInfo::Ctor(value)) => {
                Some((name.clone(), value.num_fields as usize))
            }
            _ => None,
        },
        ExprNode::Lit {
            literal: Literal::Nat(_),
        } => Some((name("Nat"), 0)),
        _ => None,
    })
}

#[derive(Clone)]
struct Rule {
    premise: Expr,
    conclusion: Expr,
    proof: Expr,
}

#[derive(Clone, Default)]
struct State {
    graph: Equalities,
    facts: Vec<Typed>,
    indices: HashMap<Expr, usize>,
    pending: VecDeque<Typed>,
    queued: HashSet<Expr>,
    rules: Vec<Rule>,
    quantifiers: Quantifiers,
    /// An unsuccessful theory query needs another attempt only after a new
    /// fact arrives. Branches clone this cache and then add their assumption.
    arithmetic_attempts: HashMap<Expr, usize>,
    /// Each existential fact is opened once along a search branch. Its witness
    /// remains local to the resulting Exists.elim proof, never a chosen value.
    opened_existentials: HashSet<Expr>,
}

impl State {
    fn enqueue(&mut self, context: &mut Context, mut fact: Typed) -> Result<(), Error> {
        fact.type_ = normalize(context, &fact.type_)?;
        if self.indices.contains_key(&fact.type_) || !self.queued.insert(fact.type_.clone()) {
            return Ok(());
        }
        if self.facts.len() + self.pending.len() >= MAX_FACTS {
            return Err(failure(SourceInferenceError::ResourceLimit));
        }
        self.pending.push_back(fact);
        Ok(())
    }

    fn observe(&mut self, context: &mut Context, proposition: &Expr) -> Result<(), Error> {
        let mut pending = vec![proposition.clone()];
        let mut seen = HashSet::new();
        while let Some(proposition) = pending.pop() {
            context.tick()?;
            let proposition = normalize(context, &proposition)?;
            if !seen.insert(proposition.clone()) {
                continue;
            }
            self.graph.intern(context, &proposition)?;
            for operator in ["And", "Or", "Iff"] {
                if let Some((left, right)) = binary(&proposition, operator) {
                    pending.push(left.clone());
                    pending.push(right.clone());
                    if operator == "Iff" {
                        pending.push(arrow(left.clone(), right.clone()));
                        pending.push(arrow(right, left));
                    }
                }
            }
            if let ExprNode::ForallE {
                binder_type, body, ..
            } = proposition.node()
                && !body.has_loose_bvars()
                && is_prop(context, binder_type)?
            {
                pending.push(binder_type.clone());
                pending.push(body.clone());
            }
        }
        Ok(())
    }

    fn truth_equality(&mut self, context: &mut Context, fact: &Typed) -> Result<(), Error> {
        let p = fact.type_.clone();
        let true_ = constant("True");
        let iff = apply(
            constant("Iff.intro"),
            [
                p.clone(),
                true_.clone(),
                lambda(p.clone(), constant("True.intro")),
                lambda(true_.clone(), fact.value.clone()),
            ],
        );
        self.graph.add(
            context,
            &Typed {
                value: apply(constant("propext"), [p.clone(), true_.clone(), iff]),
                type_: equality::equation(Level::one(), Expr::sort(Level::zero()), p, true_),
            },
        )
    }

    fn expand(&mut self, context: &mut Context, fact: Typed) -> Result<(), Error> {
        self.quantifiers
            .register(context, &fact, &[], PatternKind::Local)?;
        self.observe(context, &fact.type_)?;
        self.graph.add(context, &fact)?;
        self.truth_equality(context, &fact)?;
        if let Some((left, right)) = binary(&fact.type_, "And") {
            for (projection, type_) in [("And.left", left.clone()), ("And.right", right.clone())] {
                self.enqueue(
                    context,
                    Typed {
                        value: apply(
                            constant(projection),
                            [left.clone(), right.clone(), fact.value.clone()],
                        ),
                        type_,
                    },
                )?;
            }
        }
        if let Some((left, right)) = binary(&fact.type_, "Iff") {
            self.graph.add(
                context,
                &Typed {
                    value: apply(
                        constant("propext"),
                        [left.clone(), right.clone(), fact.value.clone()],
                    ),
                    type_: equality::equation(
                        Level::one(),
                        Expr::sort(Level::zero()),
                        left.clone(),
                        right.clone(),
                    ),
                },
            )?;
            self.rules.push(Rule {
                premise: left.clone(),
                conclusion: right.clone(),
                proof: apply(
                    constant("Iff.mp"),
                    [left.clone(), right.clone(), fact.value.clone()],
                ),
            });
            self.rules.push(Rule {
                premise: right.clone(),
                conclusion: left.clone(),
                proof: apply(constant("Iff.mpr"), [left, right, fact.value.clone()]),
            });
        }
        if let ExprNode::ForallE {
            binder_type, body, ..
        } = fact.type_.node()
            && !body.has_loose_bvars()
            && is_prop(context, binder_type)?
        {
            self.rules.push(Rule {
                premise: binder_type.clone(),
                conclusion: body.clone(),
                proof: fact.value.clone(),
            });
            if *body == constant("False") {
                self.negated_existential(context, binder_type, &fact.value)?;
                let iff = apply(
                    constant("Iff.intro"),
                    [
                        binder_type.clone(),
                        constant("False"),
                        fact.value.clone(),
                        lambda(constant("False"), false_elim(binder_type.clone(), bound())),
                    ],
                );
                self.graph.add(
                    context,
                    &Typed {
                        value: apply(
                            constant("propext"),
                            [binder_type.clone(), constant("False"), iff],
                        ),
                        type_: equality::equation(
                            Level::one(),
                            Expr::sort(Level::zero()),
                            binder_type.clone(),
                            constant("False"),
                        ),
                    },
                )?;
            }
        }
        Ok(())
    }

    fn truth(&mut self, context: &mut Context, target: &Expr) -> Result<Option<Expr>, Error> {
        let target = normalize(context, target)?;
        if let Some(index) = self.indices.get(&target) {
            return Ok(Some(self.facts[*index].value.clone()));
        }
        if let Some(index) = self.indices.get(&constant("False")) {
            return Ok(Some(false_elim(target, self.facts[*index].value.clone())));
        }
        if target == constant("True") {
            return Ok(Some(constant("True.intro")));
        }
        if let Some((_, _, left, right)) = equality_target(&target)
            && let Some(proof) = self.graph.equation(context, &left, &right)?
        {
            return Ok(Some(proof));
        }
        Ok(self
            .graph
            .equation(context, &target, &constant("True"))?
            .map(|proof| {
                apply(
                    Expr::const_(name("Eq.mpr"), vec![Level::zero()]),
                    [target, constant("True"), proof, constant("True.intro")],
                )
            }))
    }

    fn negative(
        &mut self,
        context: &mut Context,
        proposition: &Expr,
    ) -> Result<Option<Expr>, Error> {
        let p = normalize(context, proposition)?;
        Ok(self
            .graph
            .equation(context, &p, &constant("False"))?
            .map(|proof| {
                lambda(
                    p.clone(),
                    apply(
                        Expr::const_(name("Eq.mp"), vec![Level::zero()]),
                        [p, constant("False"), proof, bound()],
                    ),
                )
            }))
    }

    fn construct(&mut self, context: &mut Context, proposition: &Expr) -> Result<(), Error> {
        if let Some((left, right)) = binary(proposition, "And") {
            if let (Some(a), Some(b)) = (self.truth(context, &left)?, self.truth(context, &right)?)
            {
                self.enqueue(
                    context,
                    Typed {
                        type_: proposition.clone(),
                        value: apply(constant("And.intro"), [left, right, a, b]),
                    },
                )?;
            }
        } else if let Some((left, right)) = binary(proposition, "Or") {
            let proof = if let Some(proof) = self.truth(context, &left)? {
                Some(apply(
                    constant("Or.inl"),
                    [left.clone(), right.clone(), proof],
                ))
            } else {
                self.truth(context, &right)?
                    .map(|proof| apply(constant("Or.inr"), [left.clone(), right.clone(), proof]))
            };
            if let Some(value) = proof {
                self.enqueue(
                    context,
                    Typed {
                        type_: proposition.clone(),
                        value,
                    },
                )?;
            }
            if let Some(index) = self.indices.get(proposition).copied() {
                let disjunction = self.facts[index].value.clone();
                if let Some(no_left) = self.negative(context, &left)? {
                    let value = apply(
                        constant("Or.elim"),
                        [
                            left.clone(),
                            right.clone(),
                            right.clone(),
                            disjunction.clone(),
                            lambda(
                                left.clone(),
                                false_elim(right.clone(), Expr::app(no_left, bound())),
                            ),
                            lambda(right.clone(), bound()),
                        ],
                    );
                    self.enqueue(
                        context,
                        Typed {
                            type_: right.clone(),
                            value,
                        },
                    )?;
                }
                if let Some(no_right) = self.negative(context, &right)? {
                    let value = apply(
                        constant("Or.elim"),
                        [
                            left.clone(),
                            right.clone(),
                            left.clone(),
                            disjunction,
                            lambda(left.clone(), bound()),
                            lambda(
                                right.clone(),
                                false_elim(left.clone(), Expr::app(no_right, bound())),
                            ),
                        ],
                    );
                    self.enqueue(context, Typed { type_: left, value })?;
                }
            }
        } else if let Some((left, right)) = binary(proposition, "Iff") {
            if let (Some(a), Some(b)) = (
                self.truth(context, &arrow(left.clone(), right.clone()))?,
                self.truth(context, &arrow(right.clone(), left.clone()))?,
            ) {
                self.enqueue(
                    context,
                    Typed {
                        type_: proposition.clone(),
                        value: apply(constant("Iff.intro"), [left, right, a, b]),
                    },
                )?;
            }
        } else if let ExprNode::ForallE {
            binder_type, body, ..
        } = proposition.node()
            && !body.has_loose_bvars()
            && is_prop(context, binder_type)?
        {
            let value = if binder_type == body {
                Some(lambda(binder_type.clone(), bound()))
            } else if let Some(proof) = self.truth(context, body)? {
                Some(lambda(binder_type.clone(), proof))
            } else {
                self.negative(context, binder_type)?.map(|proof| {
                    lambda(
                        binder_type.clone(),
                        false_elim(body.clone(), Expr::app(proof, bound())),
                    )
                })
            };
            if let Some(value) = value {
                self.enqueue(
                    context,
                    Typed {
                        type_: proposition.clone(),
                        value,
                    },
                )?;
            }
        }
        Ok(())
    }

    fn saturate(&mut self, context: &mut Context, target: &Expr) -> Result<Option<Expr>, Error> {
        loop {
            while let Some(fact) = self.pending.pop_front() {
                context.tick()?;
                self.queued.remove(&fact.type_);
                if self.indices.contains_key(&fact.type_) {
                    continue;
                }
                self.indices.insert(fact.type_.clone(), self.facts.len());
                self.facts.push(fact.clone());
                self.expand(context, fact)?;
            }
            self.graph.saturate(context)?;
            for evidence in std::mem::take(&mut self.graph.consequences) {
                context.tick()?;
                if let Some((_, _, left, right)) = equality_target(&evidence.type_)
                    && let (Some((left_name, fields)), Some((right_name, _))) = (
                        constructor_shape(context, &left)?,
                        constructor_shape(context, &right)?,
                    )
                {
                    // Do not let the generic injection helper unfold a
                    // semireducible function that grind treats as uninterpreted.
                    if let Some(false_) = context.constructor_clash_evidence(&evidence)? {
                        self.enqueue(context, false_)?;
                    } else if left_name == right_name {
                        for index in 0..fields {
                            context.tick()?;
                            if let Some(field) =
                                context.constructor_injection_evidence(&evidence, index)?
                            {
                                self.enqueue(context, field)?;
                            }
                        }
                    }
                }
            }
            if let Some(proof) = self.truth(context, target)? {
                return Ok(Some(proof));
            }
            for rule in self.rules.clone() {
                context.tick()?;
                if let Some(premise) = self.truth(context, &rule.premise)? {
                    self.enqueue(
                        context,
                        Typed {
                            type_: rule.conclusion,
                            value: Expr::app(rule.proof, premise),
                        },
                    )?;
                }
            }
            let propositions: Vec<_> = self
                .graph
                .nodes
                .iter()
                .filter(|node| node.proposition)
                .map(|node| node.term.clone())
                .collect();
            for proposition in propositions {
                context.tick()?;
                if let Some(value) = self.truth(context, &proposition)? {
                    self.enqueue(
                        context,
                        Typed {
                            type_: proposition.clone(),
                            value,
                        },
                    )?;
                }
                self.construct(context, &proposition)?;
            }
            if self.pending.is_empty() {
                let instances = self.quantifiers.instantiate(context, &self.graph)?;
                for instance in instances {
                    self.enqueue(context, instance)?;
                }
            }
            if self.pending.is_empty()
                && let Some(proof) = self.arithmetic(context, target)?
            {
                return Ok(Some(proof));
            }
            if self.pending.is_empty() {
                return Ok(None);
            }
        }
    }

    fn arithmetic_congruence_candidates(
        &self,
        context: &mut Context,
        mut pending: Vec<(Expr, Expr)>,
    ) -> Result<Vec<Expr>, Error> {
        // Traverse aligned terms from observed equalities or applications with
        // shared function classes. Unrelated graph terms need no solver query.
        let mut seen = HashSet::new();
        let mut candidates = Vec::new();
        while let Some((left, right)) = pending.pop() {
            context.tick()?;
            if left == right || !seen.insert((left.clone(), right.clone())) {
                continue;
            }
            if seen.len() > MAX_FACTS {
                return Err(failure(SourceInferenceError::ResourceLimit));
            }
            if let (ExprNode::App { f, a }, ExprNode::App { f: g, a: b }) =
                (left.node(), right.node())
            {
                pending.push((f.clone(), g.clone()));
                pending.push((a.clone(), b.clone()));
            }
            let Some(type_) = context.known_type(&left)? else {
                continue;
            };
            let type_ = normalize(context, &type_)?;
            if ![constant("Nat"), constant("Int")].contains(&type_) {
                continue;
            }
            let Some(right_type) = context.known_type(&right)? else {
                continue;
            };
            if normalize(context, &right_type)? == type_
                && !self.graph.equivalent(context, &left, &right)?
            {
                candidates.push(equality::equation(Level::one(), type_, left, right));
            }
        }
        Ok(candidates)
    }

    fn arithmetic(&mut self, context: &mut Context, target: &Expr) -> Result<Option<Expr>, Error> {
        if context.source_scope.arithmetic.is_none()
            || !context
                .txn
                .env
                .contains(&name("Lean.Omega.Constraint.addInequality_sat"))
        {
            return Ok(None);
        }
        let mut facts = VecDeque::new();
        for fact in &self.facts {
            context.tick()?;
            if context.omega_arithmetic_proposition(&fact.type_)? {
                facts.push_back((fact.type_.clone(), fact.value.clone()));
            }
        }
        // First detect contradictory arithmetic facts; then prove arithmetic
        // propositions already observed by the equality/propositional engine.
        // This feeds implication premises and E-matching consequences back into
        // saturation instead of treating arithmetic as a final-goal-only tactic.
        let mut candidates = Vec::new();
        if !facts.is_empty() {
            candidates.push(constant("False"));
        }
        candidates.push(target.clone());
        candidates.extend(
            self.graph
                .nodes
                .iter()
                .filter(|node| node.proposition)
                .map(|node| node.term.clone()),
        );
        let mut congruence = Some(
            candidates
                .iter()
                .filter_map(equality_target)
                .map(|(_, _, left, right)| (left, right))
                .collect(),
        );
        let mut application_congruence = false;
        let mut candidates = VecDeque::from(candidates);
        loop {
            // Let a newly proved argument equality reach congruence closure
            // before unrelated application queries consume the remaining budget.
            if application_congruence && !self.pending.is_empty() {
                return Ok(None);
            }
            if candidates.is_empty() {
                // Direct arithmetic and newly derived propositional facts get
                // the first chance to close the goal. An unrelated large
                // equality must not exhaust congruence search before that.
                if !self.pending.is_empty() {
                    return Ok(None);
                }
                let pairs = if let Some(pairs) = congruence.take() {
                    pairs
                } else if !application_congruence {
                    application_congruence = true;
                    self.graph.arithmetic_arguments(context)?
                } else {
                    return Ok(None);
                };
                candidates.extend(self.arithmetic_congruence_candidates(context, pairs)?);
                continue;
            }
            let Some(proposition) = candidates.pop_front() else {
                return Ok(None);
            };
            context.tick()?;
            if self.arithmetic_attempts.get(&proposition) == Some(&self.facts.len())
                || self.indices.contains_key(&proposition)
            {
                continue;
            }
            if proposition != constant("False")
                && !context.omega_arithmetic_proposition(&proposition)?
            {
                continue;
            }
            self.arithmetic_attempts
                .insert(proposition.clone(), self.facts.len());
            let before = context.clone();
            let result = context.omega_proof_from_facts(&proposition, facts.clone());
            // A certificate attempt must not leave decision instances, local
            // assumptions or assignments behind, even when it succeeds. Its
            // returned proof binds its private assumptions; work stays charged.
            restore(context, before);
            let proof = match result {
                Ok(proof) => proof,
                Err(NatDefinitionElabError::Inference(SourceInferenceError::Tactic(
                    TacticError::ArithmeticNoContradiction | TacticError::ArithmeticUnsupported,
                ))) => continue,
                // Invalid certificates, cancellation and exhausted budgets are
                // never converted to a failed search that `try` could recover.
                Err(error) => return Err(error),
            };
            if proposition == constant("False") {
                return Ok(Some(false_elim(target.clone(), proof)));
            }
            if &proposition == target {
                return Ok(Some(proof));
            }
            self.enqueue(
                context,
                Typed {
                    type_: proposition,
                    value: proof,
                },
            )?;
        }
    }

    fn solve(
        &mut self,
        context: &mut Context,
        target: &Expr,
        depth: usize,
    ) -> Result<Option<Expr>, Error> {
        if let Some(proof) = self.saturate(context, target)? {
            return Ok(Some(proof));
        }
        if let Some(fact) = self.unopened_existential(context)? {
            return self.eliminate_existential(context, target, depth, &fact);
        }
        let mut propositions = vec![target.clone()];
        propositions.extend(
            self.graph
                .nodes
                .iter()
                .filter(|node| node.proposition)
                .map(|node| node.term.clone()),
        );
        let mut selected = None;
        for proposition in propositions {
            context.tick()?;
            if proposition == constant("True")
                || proposition == constant("False")
                || matches!(proposition.node(), ExprNode::ForallE { .. })
                || ["And", "Or", "Iff"]
                    .iter()
                    .any(|operator| binary(&proposition, operator).is_some())
                || self.truth(context, &proposition)?.is_some()
                || self.negative(context, &proposition)?.is_some()
            {
                continue;
            }
            selected = Some(proposition);
            break;
        }
        let Some(proposition) = selected else {
            return Ok(None);
        };
        if depth >= MAX_SPLITS {
            return Err(failure(SourceInferenceError::ResourceLimit));
        }
        let mut branches = Vec::new();
        for hypothesis in [
            proposition.clone(),
            arrow(proposition.clone(), constant("False")),
        ] {
            let before = context.clone();
            let mut branch = self.clone();
            let local = context.equality_local(hypothesis.clone())?;
            context.txn.lctx.add_param(
                local.id.clone(),
                local.user_name.clone(),
                hypothesis.clone(),
                BinderInfo::Default,
            );
            let result = (|| {
                branch.enqueue(
                    context,
                    Typed {
                        value: Expr::fvar(local.id.clone()),
                        type_: hypothesis,
                    },
                )?;
                branch
                    .solve(context, target, depth + 1)?
                    .map(|proof| context.close_equality_binder(&local, proof, true))
                    .transpose()
            })();
            restore(context, before);
            let Some(proof) = result? else {
                return Ok(None);
            };
            branches.push(proof);
        }
        Ok(Some(apply(
            constant("Classical.byCases"),
            [
                proposition,
                target.clone(),
                branches[0].clone(),
                branches[1].clone(),
            ],
        )))
    }
}

impl Context {
    fn grind_pattern_kind(&mut self, syntax: &Syntax) -> Result<Option<PatternKind>, Error> {
        let parts = expect_null_args(syntax, "grind modifier")?;
        if parts.is_empty() {
            return Ok(None);
        }
        let [modifier] = parts else {
            return Err(unsupported());
        };
        let [modifier] = expect_node(
            modifier,
            &parser_kind(&["Attr", "grindMod"]),
            1,
            "grind modifier",
        )?
        else {
            return Err(unsupported());
        };
        let Syntax::Node { kind, args, .. } = modifier else {
            return Err(unsupported());
        };
        for (node, text, selection) in [
            ("grindUsr", "usr", PatternKind::User),
            ("grindFunCC", "funCC", PatternKind::FunCC),
        ] {
            if *kind == parser_kind(&["Attr", node]) {
                let [keyword] = args.as_slice() else {
                    return Err(unsupported());
                };
                expect_atom(keyword, text, "grind modifier")?;
                return Ok(Some(selection));
            }
        }
        for (node, atoms, selection) in [
            ("grindEq", &["="][..], PatternKind::EqualityLeft),
            ("grindEqRhs", &["=", "_"][..], PatternKind::EqualityRight),
            (
                "grindEqBoth",
                &["_", "=", "_"][..],
                PatternKind::EqualityBoth,
            ),
        ] {
            if *kind != parser_kind(&["Attr", node]) {
                continue;
            }
            if args.len() != atoms.len() + 1 {
                return Err(unsupported());
            }
            for (atom, text) in args.iter().zip(atoms) {
                expect_atom(atom, text, "grind equality modifier")?;
            }
            if !expect_null_args(&args[atoms.len()], "grind generalization")?.is_empty() {
                return Err(unsupported());
            }
            return Ok(Some(selection));
        }
        for (node, spellings, generalize, selection) in [
            ("grindFwd", ["→", "->"], false, PatternKind::Forward),
            ("grindBwd", ["←", "<-"], true, PatternKind::Backward),
            ("grindLR", ["⇒", "=>"], false, PatternKind::LeftRight),
            ("grindRL", ["⇐", "<="], false, PatternKind::RightLeft),
            ("grindDef", [".", "·"], true, PatternKind::Default),
        ] {
            if *kind != parser_kind(&["Attr", node]) {
                continue;
            }
            if args.len() != 1 + usize::from(generalize)
                || (generalize && !expect_null_args(&args[1], "grind generalization")?.is_empty())
            {
                return Err(unsupported());
            }
            let [token] = expect_node(
                &args[0],
                &Name::from_components(["patternIgnore"]),
                1,
                "grind direction",
            )?
            else {
                return Err(unsupported());
            };
            for spelling in spellings {
                if let Ok([atom]) = expect_node(
                    token,
                    &Name::from_components(["token", spelling]),
                    1,
                    "grind direction token",
                ) {
                    expect_atom(atom, spelling, "grind direction")?;
                    return Ok(Some(selection));
                }
            }
            return Err(unsupported());
        }
        Err(unsupported())
    }

    fn grind_parameters<'a>(
        &mut self,
        syntax: &'a Syntax,
    ) -> Result<Vec<(&'a Syntax, Option<PatternKind>)>, Error> {
        let parts = expect_null_args(syntax, "grind parameters")?;
        if parts.is_empty() {
            return Ok(Vec::new());
        }
        let [open, entries, close] = parts else {
            return Err(unsupported());
        };
        expect_atom(open, "[", "grind parameters")?;
        expect_atom(close, "]", "grind parameters")?;
        let entries = expect_null_args(entries, "grind parameters")?;
        if !entries.is_empty() && entries.len() % 2 == 0 {
            return Err(unsupported());
        }
        let mut terms = Vec::new();
        for (index, entry) in entries.iter().enumerate() {
            self.tick()?;
            if index % 2 == 1 {
                expect_atom(entry, ",", "grind parameter separator")?;
                continue;
            }
            let [entry] = expect_node(
                entry,
                &parser_kind(&["Tactic", "grindParam"]),
                1,
                "grind parameter",
            )
            .map_err(|_| unsupported())?
            else {
                return Err(unsupported());
            };
            let [modifier, term] = expect_node(
                entry,
                &parser_kind(&["Tactic", "grindLemma"]),
                2,
                "grind lemma",
            )
            .map_err(|_| unsupported())?
            else {
                return Err(unsupported());
            };
            terms.push((term, self.grind_pattern_kind(modifier)?));
        }
        Ok(terms)
    }

    fn grind_global_lemma(&mut self, resolved: &Name) -> Result<(Typed, Vec<Name>), Error> {
        self.grind_global_evidence(resolved, false)
    }

    fn grind_global_evidence(
        &mut self,
        resolved: &Name,
        user_pattern: bool,
    ) -> Result<(Typed, Vec<Name>), Error> {
        let info = self
            .txn
            .env
            .find(resolved)
            .cloned()
            .ok_or_else(unsupported)?;
        let admitted = match &info {
            fln_env::constants::ConstantInfo::Thm(_)
            | fln_env::constants::ConstantInfo::Axiom(_)
            | fln_env::constants::ConstantInfo::Ctor(_) => true,
            fln_env::constants::ConstantInfo::Defn(definition) => {
                user_pattern && definition.safety == fln_env::constants::DefinitionSafety::Safe
            }
            fln_env::constants::ConstantInfo::Opaque(value) => {
                if !user_pattern && !value.is_unsafe {
                    return Err(invalid_parameter(format!(
                        "invalid `grind` parameter, `{}` is not a theorem, definition, or inductive type",
                        resolved.to_display_string()
                    )));
                }
                user_pattern && !value.is_unsafe
            }
            _ => false,
        };
        if !admitted {
            return Err(unsupported());
        }
        let base = info.constant_val();
        let mut level_params = Vec::new();
        for _ in &base.level_params {
            // These names belong to this matching template, never to the
            // caller's universe context. Every one must be instantiated
            // from the selected ground applications before proof use.
            level_params.push(self.fresh_name()?);
        }
        let levels: Vec<_> = level_params.iter().cloned().map(Level::param).collect();
        let evidence = Typed {
            value: Expr::const_(resolved.clone(), levels.clone()),
            type_: self.instantiate_params(&base.type_, &base.level_params, &levels)?,
        };
        let evidence = Typed {
            value: normalize(self, &evidence.value)?,
            type_: normalize(self, &evidence.type_)?,
        };
        if !is_prop(self, &evidence.type_)? {
            return Err(unsupported());
        }
        Ok((evidence, level_params))
    }

    fn grind_registered_pattern(
        &mut self,
        quantifiers: &mut Quantifiers,
        row: &crate::grind_patterns::GrindPattern,
    ) -> Result<(), Error> {
        self.tick()?;
        let (evidence, level_params) = self.grind_global_evidence(&row.declaration, true)?;
        quantifiers.register_explicit(self, &evidence, &level_params, row)
    }

    /// Bare names use global resolution first, even under a same-named local.
    /// Parenthesized parameters instead go through ordinary term elaboration.
    fn grind_parameter_name(&mut self, syntax: &Syntax) -> Result<Option<Name>, Error> {
        let Syntax::Ident {
            val, preresolved, ..
        } = syntax
        else {
            return Ok(None);
        };
        if !preresolved.is_empty() {
            return self.resolve_identifier_name(syntax).map(|(name, _)| name);
        }
        match self.resolve_global_source_candidates(val)? {
            Ok(Some(resolved)) => Ok(Some(resolved)),
            Ok(None) if self.txn.lctx.find_by_user_name(val).is_some() => {
                Err(invalid_parameter(format!(
                    "redundant parameter `{}`, `grind` uses local hypotheses automatically",
                    val.to_display_string()
                )))
            }
            Ok(None) => Err(failure(SourceInferenceError::UnknownConstant(val.clone()))),
            Err(_) => Err(unsupported()),
        }
    }

    /// A selected definition contributes its admitted equations, each with its
    /// left-hand side as a trigger. The source command stream realizes those
    /// equations through both checker seats before this tactic can read them.
    fn grind_definition_equations(
        &mut self,
        syntax: &Syntax,
        resolved: &Name,
        modifier: Option<PatternKind>,
    ) -> Result<Option<Vec<Name>>, Error> {
        let Some(fln_env::constants::ConstantInfo::Defn(definition)) = self.txn.env.find(resolved)
        else {
            return Ok(None);
        };
        if definition.safety != fln_env::constants::DefinitionSafety::Safe {
            return Err(unsupported());
        }
        let reducibility = crate::reducibility::table(&self.txn.env).map_err(|problem| {
            failure(SourceInferenceError::Unification(Box::new(
                UnificationError::Reducibility(problem),
            )))
        })?;
        if reducibility.get(resolved).map_or(
            definition.hints == fln_env::constants::ReducibilityHints::Abbrev,
            |status| status == crate::reducibility::Reducibility::Reducible,
        ) {
            return Err(invalid_parameter(format!(
                "`{}` is a reducible definition, `grind` automatically unfolds them",
                resolved.to_display_string()
            )));
        }
        if !matches!(
            modifier,
            None | Some(PatternKind::Default | PatternKind::EqualityLeft)
        ) {
            return Err(invalid_parameter(format!(
                "invalid `grind` parameter, `{}` is a definition, the only acceptable (and redundant) modifier is '='",
                resolved.to_display_string()
            )));
        }
        // A proof defined with def has no equation theorems. In contrast,
        // missing metadata for a data definition is still a capability gap.
        let definition_type = definition.base.type_.clone();
        if is_prop(self, &definition_type)? {
            return Err(invalid_parameter(format!(
                "failed to generate equation theorems for `{}`",
                resolved.to_display_string()
            )));
        }
        let Some((owner, equations)) = self.rewrite_rule_equations(syntax)? else {
            return Err(unsupported());
        };
        if &owner != resolved {
            return Err(unsupported());
        }
        Ok(Some(equations))
    }

    fn grind_term_parameter(&mut self, syntax: &Syntax, modified: bool) -> Result<Typed, Error> {
        // As for rewrite/simp, do not re-enter the proof driver through a
        // syntax client while this proof worklist frame is active.
        let mut pending = vec![syntax];
        while let Some(term) = pending.pop() {
            self.tick()?;
            if let Syntax::Node { kind, args, .. } = term {
                if kind == &parser_kind(&["Term", "byTactic"]) {
                    return Err(unsupported());
                }
                pending.extend(args);
            }
        }
        let evidence = self.term(syntax, None)?;
        let raw_type = self.instantiate(&evidence.type_)?;
        let evidence = Typed {
            value: normalize(self, &evidence.value)?,
            type_: normalize(self, &raw_type)?,
        };
        if !is_prop(self, &evidence.type_)? {
            return Err(invalid_parameter(
                "invalid `grind` parameter, proof term expected",
            ));
        }
        if modified && !matches!(raw_type.node(), ExprNode::ForallE { .. }) {
            return Err(invalid_parameter(
                "invalid `grind` parameter, modifier is redundant since the parameter type is not a `forall`",
            ));
        }
        Ok(evidence)
    }

    pub(super) fn grind_proof_goal(
        &mut self,
        mut goal: ProofGoal,
        syntax: &[Syntax],
    ) -> Result<(), Error> {
        self.require_declared_tactic(&["Lean", "Parser", "Tactic", "grind"])?;
        if !self.txn.env.contains(&name("Lean.Parser.Tactic.grind")) {
            return Err(failure(SourceInferenceError::UnknownConstant(name(
                "Lean.Parser.Tactic.grind",
            ))));
        }
        let [keyword, config, only, parameters, interactive] = syntax else {
            return Err(unsupported());
        };
        expect_atom(keyword, "grind", "grind tactic")?;
        if expect_default_config(config, "grind configuration").is_err() {
            return Err(unsupported());
        }
        let only = match expect_null_args(only, "grind only")? {
            [] => false,
            [keyword] => {
                expect_atom(keyword, "only", "grind only")?;
                true
            }
            _ => return Err(unsupported()),
        };
        if !expect_null_args(interactive, "grind interactive block")?.is_empty() {
            return Err(unsupported());
        }
        let parameters = self.grind_parameters(parameters)?;
        let before = self.clone();
        let result = (|| {
            self.txn.lctx = goal.lctx.clone();
            loop {
                let target = normalize(self, &goal.target)?;
                if !matches!(
                    target.node(),
                    ExprNode::ForallE { .. } | ExprNode::LetE { .. }
                ) {
                    break;
                }
                self.tick()?;
                let name = self.fresh_name()?;
                self.introduce_proof_binder(&mut goal, name)?;
            }
            goal.lctx = self.txn.lctx.clone();
            let target = normalize(self, &goal.target)?;
            if !is_prop(self, &target)? {
                return Err(unsupported());
            }
            let mut state = State::default();
            // The pin retains function congruence tags under `only`.
            state.graph.fun_cc = crate::grind_patterns::fun_cc(&self.txn.env)
                .map_err(crate::source::grind_patterns::registry_error)?;
            state.observe(self, &target)?;
            for local in goal.lctx.decls().to_vec() {
                self.tick()?;
                if !self.is_matrix_hypothesis(&local) && is_prop(self, &local.type_)? {
                    state.enqueue(
                        self,
                        Typed {
                            type_: local.type_,
                            value: Expr::fvar(local.id),
                        },
                    )?;
                }
            }
            let registered = crate::grind_patterns::Rows::read(&self.txn.env)
                .map_err(crate::source::grind_patterns::registry_error)?;
            let mut extra_facts = Vec::new();
            if !only {
                for row in registered.iter() {
                    self.grind_registered_pattern(&mut state.quantifiers, row)?;
                }
            }
            for (parameter, modifier) in parameters {
                let declaration = self.grind_parameter_name(parameter)?;
                if let Some(name) = &declaration {
                    // Global names bypass ordinary term elaboration.
                    self.record_constant_use(parameter, name)?;
                }
                if matches!(modifier, Some(PatternKind::User | PatternKind::FunCC)) {
                    // The pin uses `usr` only to restore a declaration's user
                    // patterns in `grind only`; ordinary `[thm]` infers patterns.
                    let Some(resolved) = declaration else {
                        return Err(invalid_parameter(
                            "invalid `grind` parameter, only global declarations are allowed with this kind of modifier",
                        ));
                    };
                    if modifier == Some(PatternKind::FunCC) {
                        state.graph.fun_cc.insert(resolved);
                        continue;
                    }
                    if !only {
                        return Err(invalid_parameter(
                            "the modifier `usr` is only relevant in parameters for `grind only`",
                        ));
                    }
                    let mut found = false;
                    for row in registered.iter() {
                        self.tick()?;
                        if row.declaration == resolved {
                            self.grind_registered_pattern(&mut state.quantifiers, row)?;
                            found = true;
                        }
                    }
                    if !found {
                        return Err(invalid_parameter(format!(
                            "invalid use of `usr` modifier, `{}` does not have patterns specified with the command `grind_pattern`",
                            resolved.to_display_string()
                        )));
                    }
                    continue;
                }
                if let Some(resolved) = &declaration
                    && let Some(equations) =
                        self.grind_definition_equations(parameter, resolved, modifier)?
                {
                    for equation in equations {
                        self.tick()?;
                        let (evidence, level_params) = self.grind_global_lemma(&equation)?;
                        if !state.quantifiers.register(
                            self,
                            &evidence,
                            &level_params,
                            PatternKind::Definition,
                        )? {
                            return Err(unsupported());
                        }
                    }
                    continue;
                }
                let (evidence, level_params) = match &declaration {
                    Some(resolved) => self.grind_global_lemma(resolved)?,
                    None => (
                        self.grind_term_parameter(parameter, modifier.is_some())?,
                        Vec::new(),
                    ),
                };
                if matches!(evidence.type_.node(), ExprNode::ForallE { .. }) {
                    // An unmodified global name takes the pin's `.infer` route, which
                    // prefers minimal indexable triggers; a term parameter does not.
                    let kind = modifier.unwrap_or(if matches!(parameter, Syntax::Ident { .. }) {
                        PatternKind::Parameter
                    } else {
                        PatternKind::Default
                    });
                    if !state
                        .quantifiers
                        .register(self, &evidence, &level_params, kind)?
                    {
                        return Err(unsupported());
                    }
                } else {
                    if !level_params.is_empty() {
                        return Err(unsupported());
                    }
                    if let Some(kind) = modifier {
                        Quantifiers::check_ground_modifier(self, &evidence, kind)?;
                    }
                    // Explicit global parameters are already active. The pin
                    // asserts unindexable facts directly and instantiates an
                    // indexed theorem with zero binders once, without waiting
                    // for a matching term (EMatch.instantiateGroundTheorem).
                    // Both contribute the original proof to saturation.
                    extra_facts.push(evidence.type_.clone());
                    state.enqueue(self, evidence)?;
                }
            }
            let external = state.quantifiers.len();
            if let Some(proof) = state.solve(self, &target, 0)? {
                return self.close_proof_goal(goal, proof);
            }
            let symbols = state.quantifiers.external_hypotheses(
                self,
                external,
                &state.graph,
                &mut extra_facts,
            )?;
            if counterexample::found(
                self,
                &target,
                extra_facts,
                symbols,
                only,
                &state.graph.fun_cc,
            )? {
                return Err(error(TacticError::GrindFailed));
            }
            Err(unsupported())
        })();
        if result.is_err() {
            restore(self, before);
        }
        result
    }
}
