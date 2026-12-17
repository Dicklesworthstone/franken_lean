//! The pin's typing of `match` patterns, replayed before the match is lowered (bead
//! `franken_lean-z8j.1.6.3`; vendored `src/Lean/Elab/Match.lean`).
//!
//! The pin elaborates each alternative's patterns as terms, left to right, against the match
//! type (`elabPatterns`). A named pattern variable is a local that unification cannot assign;
//! `_`, a `?x` hole and an implicit constructor argument are natural metavariables it can
//! (`BuiltinTerm.lean:65`, under `inPattern`). A constructor's explicit arguments are elaborated
//! against its binder types before its own type meets the expected one, which is propagated first
//! only when the result type depends on no remaining argument (`App.lean`,
//! `getResultingTypeCore?`). When a top-level pattern's type does not unify, the pattern is
//! elaborated again against the discriminant type with its indices erased, and the match is
//! refined only along a path that reaches a free variable through applications of one constructor
//! (`findDiscrRefinementPath`): the index at that path in the discriminant's own type becomes a
//! new discriminant with a hole pattern (`getIndexToInclude?`, `elabMatchAltViews`), unless it
//! already is one. Otherwise the first error stands. A nested pattern is never refined.
//!
//! FrankenLean's own lowering solves index equations the pin leaves alone, so it admitted matches
//! the pin refuses: `.cons k x _` against `Vec Nat 2` (`k + 1 =?= 2` with `k` rigid, and no path
//! from a literal), or `.cons k x .nil` against `Vec Nat n` (a nested `Vec.nil` against
//! `Vec Nat k`). This module replays the pin's decision on a model whose definitional equality
//! answers yes, no or unknown, and refuses a match only when every step of that decision was
//! decided. Aliases and let-bound indices use metered source head reduction at the pin's
//! transparency. A form it does not model (a literal of another type, an anonymous constructor)
//! leaves the match to the lowering as before; universe levels are not compared, which can only
//! admit. The original discriminant types remain intact for refinement and abstraction.
use super::*;
use fln_env::constants::ConstantInfo;
use std::collections::{HashMap, HashSet};

/// Deeper expressions than this are outside the model; each step is one bounded frame.
const DEPTH: usize = 96;
/// Refinement rounds before the model gives up; each adds a discriminant.
const ROUNDS: usize = 16;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Answer {
    Yes,
    No,
    Unknown,
}

/// How the pin's elaboration of a pattern ended, when it did not succeed.
enum Stop {
    /// The pin's `Type mismatch` or `Application type mismatch`: the types, rendered.
    Mismatch(String, String),
    /// Outside the model: the pin's answer is not known here.
    Unknown,
}

type Step<T> = Result<Result<T, Stop>, NatDefinitionElabError>;

/// A discriminant of the match being replayed.
#[derive(Clone)]
struct Discriminant {
    value: Expr,
    /// `inferType discr`, over the original locals: `getIndexToInclude?` walks this one.
    type_: Expr,
    /// Its binder type in the match type, earlier discriminants abstracted to placeholders
    /// (`elabMatchTypeAndDiscrs`'s `kabstract`).
    slot: Expr,
    placeholder: FVarId,
}

/// An index term after the pin's `whnfD`, as far as `findDiscrRefinementPath` reads it.
enum Shape {
    Var,
    /// A constructor application and its arguments (a positive Nat offset is `Nat.succ`).
    Constructor(Name, Vec<Expr>),
    /// A literal, an unassigned metavariable or a constant: no path goes through it.
    Atomic,
}

/// A path to an index (`findDiscrRefinementPath`), none, or outside the model.
enum Path {
    Found(Vec<usize>),
    None,
    Unknown,
}

struct Model<'c> {
    cx: &'c mut Context,
    assigned: HashMap<Name, Expr>,
    next: u64,
    /// Source names of pattern variables and placeholders, for messages.
    names: HashMap<FVarId, Name>,
    /// Arguments whose elaboration the pin postponed (application mode): synthetic placeholders
    /// that no unification assigns before the application meets its expected type.
    placeholders: HashSet<Name>,
    /// Application mode: an unassigned metavariable applied to arguments is the pin's stuck
    /// equation, which fails against a rigid term (measured, see `check_application_typing`).
    applications: bool,
    /// Original tagged applications must additionally pass real native term
    /// elaboration and the kernel; this rejection model is not positive typing
    /// evidence (in particular it deliberately abstracts universe equality).
    definition_obligations: Vec<(Syntax, Expr)>,
    source_holes: HashMap<usize, Name>,
    verify_definitions: bool,
}

#[derive(Clone, Default)]
struct Variables {
    values: HashMap<Name, Expr>,
    /// `PatternVar.collect` creates variable-type holes in this local-context order.
    order: HashMap<Name, usize>,
    types: Vec<(Name, Expr)>,
    witness: Vec<WitnessLocal>,
}

#[derive(Clone)]
struct WitnessLocal {
    name: Name,
    id: FVarId,
    value: Expr,
    type_: Expr,
    hole: bool,
}

/// Observations belong only to live source/expansion trees. Addresses are
/// identities, never dereferenced: each frame watches the nodes of its own
/// borrowed tree and is removed before that tree leaves the evaluator. An
/// owned macro expansion is collapsed into its caller's observation before
/// its nodes can be reused by a later expansion.
#[derive(Clone, Default)]
pub(super) struct ApplicationSyntax {
    frames: Vec<SyntaxFrame>,
}

#[derive(Clone, Default)]
struct SyntaxFrame {
    nodes: HashSet<usize>,
    replacements: HashMap<usize, Syntax>,
}

pub(super) struct ApplicationCheck {
    context: Box<Context>,
    expected: Expr,
    frame: usize,
}

impl ApplicationSyntax {
    pub(super) fn depth(&self) -> usize {
        self.frames.len()
    }

    pub(super) fn truncate(&mut self, depth: usize) {
        self.frames.truncate(depth);
    }
}

fn syntax_address(syntax: &Syntax) -> usize {
    std::ptr::from_ref(syntax).addr()
}

impl Context {
    fn observe_application_syntax(
        &mut self,
        syntax: &Syntax,
    ) -> Result<usize, NatDefinitionElabError> {
        let mut frame = SyntaxFrame::default();
        let mut pending = vec![syntax];
        while let Some(syntax) = pending.pop() {
            self.tick()?;
            frame.nodes.insert(syntax_address(syntax));
            if let Syntax::Node { args, .. } = syntax {
                pending.extend(args);
            }
        }
        let index = self.application_syntax.frames.len();
        self.application_syntax.frames.push(frame);
        Ok(index)
    }

    fn take_application_syntax(
        &mut self,
        index: usize,
    ) -> Result<SyntaxFrame, NatDefinitionElabError> {
        if self.application_syntax.frames.len() != index + 1 {
            return Err(failure(SourceInferenceError::Scope));
        }
        self.application_syntax
            .frames
            .pop()
            .ok_or_else(|| failure(SourceInferenceError::Scope))
    }

    fn observed_application_syntax(
        &mut self,
        syntax: &Syntax,
        frame: &SyntaxFrame,
    ) -> Result<Syntax, NatDefinitionElabError> {
        enum Task<'a> {
            Visit(&'a Syntax),
            Build(&'a Syntax, usize),
        }
        let mut pending = vec![Task::Visit(syntax)];
        let mut values = Vec::new();
        while let Some(task) = pending.pop() {
            self.tick()?;
            match task {
                Task::Visit(syntax) => {
                    if let Some(replacement) = frame.replacements.get(&syntax_address(syntax)) {
                        // Descendant observations were already folded into this
                        // replacement while its owned expansion was still alive.
                        values.push(self.copy_pattern_syntax(replacement)?);
                    } else if let Syntax::Node { args, .. } = syntax {
                        pending.push(Task::Build(syntax, values.len()));
                        pending.extend(args.iter().rev().map(Task::Visit));
                    } else {
                        values.push(syntax.clone());
                    }
                }
                Task::Build(syntax, start) => {
                    let Syntax::Node { info, kind, .. } = syntax else {
                        return Err(failure(SourceInferenceError::Scope));
                    };
                    let args = values.split_off(start);
                    values.push(Syntax::Node {
                        info: *info,
                        kind: kind.clone(),
                        args,
                    });
                }
            }
        }
        values
            .pop()
            .ok_or_else(|| failure(SourceInferenceError::Scope))
    }

    /// Preserve the original rejection model, but let normal term visits
    /// decide the syntax a macro actually produces. Calling the provider here
    /// would execute stateful macros twice or ahead of an earlier argument.
    pub(super) fn begin_application_typing(
        &mut self,
        syntax: &Syntax,
        expected: &Expr,
    ) -> Result<Option<ApplicationCheck>, NatDefinitionElabError> {
        let mut head = syntax;
        while let Some(inner) = parenthesized_inner(head)? {
            head = inner;
        }
        let application = head.kind() == Some(&parser_kind(&["Term", "app"]));
        let mut deferred = false;
        if application && let Some(provider) = self.source_scope.tactic_macros.clone() {
            let ident = Name::from_components(["ident"]);
            let mut pending = vec![syntax];
            while let Some(node) = pending.pop() {
                self.tick()?;
                let kind = match node {
                    Syntax::Ident { .. } => Some(&ident),
                    Syntax::Node { kind, .. }
                        if self.tactic_macro_terms != 0
                            || fln_parse::extensions::is_atomic_macro_kind(kind) =>
                    {
                        Some(kind)
                    }
                    _ => None,
                };
                if kind.is_some_and(|kind| provider.0.contains(kind)) {
                    deferred = true;
                    break;
                }
                if let Syntax::Node { args, .. } = node {
                    pending.extend(args);
                }
            }
        }
        if !deferred {
            self.check_application_typing(syntax, expected)?;
            return Ok(None);
        }
        let expected = self.instantiate(expected)?;
        if expected.has_expr_mvar() || expected.has_loose_bvars() {
            // The rejection model already declines unresolved expected types.
            // Do not freeze a later, more constrained type in their place.
            return Ok(None);
        }
        let mut context = Box::new(self.clone());
        // The replay reads the original locals and metavariables, not later
        // assignments made while checking the completed application. Its
        // observation identities must not outlive their borrowed trees.
        context.application_syntax = ApplicationSyntax::default();
        let frame = self.observe_application_syntax(syntax)?;
        Ok(Some(ApplicationCheck {
            context,
            expected,
            frame,
        }))
    }

    pub(super) fn finish_application_typing(
        &mut self,
        syntax: &Syntax,
        mut check: ApplicationCheck,
    ) -> Result<(), NatDefinitionElabError> {
        let frame = self.take_application_syntax(check.frame)?;
        let observed = self.observed_application_syntax(syntax, &frame)?;
        // Speculation never refunds work. The independent replay consumes the
        // same declaration budget as the actual elaboration that preceded it.
        check.context.txn.budget.heartbeats_consumed = self.txn.budget.heartbeats_consumed;
        let result = check
            .context
            .check_application_typing(&observed, &check.expected);
        self.txn.budget.heartbeats_consumed = check.context.txn.budget.heartbeats_consumed;
        result
    }

    /// Pattern preparation may own a rewritten copy of the source. Keep the
    /// pre-preparation typing snapshot, but observe the tree the worklist will
    /// actually visit. No provider is called while rebinding these identities.
    pub(super) fn bind_application_typing(
        &mut self,
        syntax: &Syntax,
        check: &ApplicationCheck,
    ) -> Result<(), NatDefinitionElabError> {
        self.take_application_syntax(check.frame)?;
        let frame = self.observe_application_syntax(syntax)?;
        if frame != check.frame {
            return Err(failure(SourceInferenceError::Scope));
        }
        Ok(())
    }

    pub(super) fn begin_macro_application_observation(
        &mut self,
        source: &Syntax,
        expanded: &Syntax,
    ) -> Result<Option<usize>, NatDefinitionElabError> {
        let address = syntax_address(source);
        if self
            .application_syntax
            .frames
            .iter()
            .any(|frame| frame.nodes.contains(&address))
        {
            self.observe_application_syntax(expanded).map(Some)
        } else {
            Ok(None)
        }
    }

    pub(super) fn finish_macro_application_observation(
        &mut self,
        source: &Syntax,
        expanded: &Syntax,
        index: usize,
    ) -> Result<(), NatDefinitionElabError> {
        let frame = self.take_application_syntax(index)?;
        let observed = self.observed_application_syntax(expanded, &frame)?;
        let address = syntax_address(source);
        for index in 0..self.application_syntax.frames.len() {
            self.tick()?;
            if self.application_syntax.frames[index]
                .nodes
                .contains(&address)
            {
                let observed = self.copy_pattern_syntax(&observed)?;
                self.application_syntax.frames[index]
                    .replacements
                    .insert(address, observed);
            }
        }
        Ok(())
    }
}

impl Context {
    /// Refuse a match the pin refuses for its patterns' types (module docs). `discriminants`
    /// are the elaborated discriminants (value, type) in order, `alternatives` its
    /// `Term.matchAlt`s as written.
    pub(super) fn check_pattern_typing(
        &mut self,
        discriminants: &[(Expr, Expr)],
        alternatives: &[Syntax],
    ) -> Result<(), NatDefinitionElabError> {
        let column_families = discriminants
            .iter()
            .map(|(_, ty)| self.inductive_family_of_type(ty))
            .collect::<Result<Vec<_>, _>>()?;
        let strict = self.has_definition_patterns_with_families(alternatives, &column_families)?;
        let mut model = Model {
            cx: self,
            assigned: HashMap::new(),
            next: 0,
            names: HashMap::new(),
            placeholders: HashSet::new(),
            applications: false,
            definition_obligations: Vec::new(),
            source_holes: HashMap::new(),
            verify_definitions: strict,
        };
        match model.run(discriminants, alternatives, strict)? {
            Some((actual, expected)) => Err(failure(SourceInferenceError::TypeMismatch {
                actual,
                expected,
            })),
            None => Ok(()),
        }
    }
}

impl Context {
    /// R1 of franken_lean-z8j.1.6.3: refuse an application the pin refuses because it postponed
    /// one of its arguments. When an explicit argument's expected type is a metavariable applied
    /// to terms (`?P 7`, `?P n` for an implicit `{P : A → Type}` the expected type was not
    /// propagated to, since the result type depends on the explicit arguments) and the
    /// argument's own type is rigid (`Bool`), `ensureArgType` fails and the coercion is
    /// postponed: the argument becomes a synthetic placeholder (`Witness.intro 7 ?m.8`). The
    /// application then meets its expected type before that placeholder is resolved, so where
    /// the result type puts the placeholder against a rigid term (`… 7 true`) the pin reports a
    /// type mismatch. So does a result type that is itself such a stuck application against a
    /// rigid expected type (`g 3 true : ?P 3` against `(fun _ => Bool) 3`). Measured at the pin
    /// on 2026-10-10 (one file per program): refused with a literal or a local index, a local
    /// value, under an ascription; accepted when `P` is given (`@`, `(P := …)`), when the
    /// result does not depend on the explicit arguments (the expected type is propagated
    /// first), and when the result mentions only `P` itself (`Sigma P`).
    pub(super) fn check_application_typing(
        &mut self,
        syntax: &Syntax,
        expected: &Expr,
    ) -> Result<(), NatDefinitionElabError> {
        let mut model = Model {
            cx: self,
            assigned: HashMap::new(),
            next: 0,
            names: HashMap::new(),
            placeholders: HashSet::new(),
            applications: true,
            definition_obligations: Vec::new(),
            source_holes: HashMap::new(),
            verify_definitions: false,
        };
        match model.application_verdict(syntax, expected)? {
            Some((actual, expected)) => Err(failure(SourceInferenceError::TypeMismatch {
                actual,
                expected,
            })),
            None => Ok(()),
        }
    }
}

/// An explicit argument as the application model reads it.
enum Argument {
    Hole,
    Numeral(u64),
    /// A value of a known type (a Boolean constant, a local without a value).
    Typed(Expr, Expr),
    /// Anything else: elaborated by the pin in ways the model does not follow.
    Other,
}

/// Head-lambda applications reduced (`(fun x => b) a` to `b[a]`), as `whnfCore` does.
fn beta(expr: Expr, depth: usize) -> Result<Expr, NatDefinitionElabError> {
    let (head, args) = spine(&expr);
    if args.is_empty() || !matches!(head.node(), ExprNode::Lam { .. }) || depth > DEPTH {
        return Ok(expr);
    }
    let mut body = head.clone();
    let mut rest = args.into_iter().cloned().collect::<Vec<_>>().into_iter();
    let mut leftover = Vec::new();
    for arg in rest.by_ref() {
        match body.node() {
            ExprNode::Lam { body: inner, .. } => {
                body = inner
                    .subst_loose(0, std::slice::from_ref(&arg))
                    .map_err(|_| failure(SourceInferenceError::Scope))?;
            }
            _ => {
                leftover.push(arg);
                break;
            }
        }
    }
    leftover.extend(rest);
    let reduced = leftover.into_iter().fold(body, Expr::app);
    beta(reduced, depth + 1)
}

fn nat() -> Name {
    Name::from_components(["Nat"])
}

fn nat_literal(value: u64) -> Expr {
    Expr::lit(Literal::Nat(fln_core::expr::NatLit::from_u64(value)))
}

fn spine(expr: &Expr) -> (&Expr, Vec<&Expr>) {
    let mut head = expr;
    let mut args = Vec::new();
    while let ExprNode::App { f, a } = head.node() {
        args.push(a);
        head = f;
    }
    args.reverse();
    (head, args)
}

fn const_name(expr: &Expr) -> Option<&Name> {
    match expr.node() {
        ExprNode::Const { name, .. } => Some(name),
        _ => None,
    }
}

fn is_const(expr: &Expr, name: &[&str]) -> bool {
    const_name(expr) == Some(&Name::from_components(name.iter().copied()))
}

/// `e = base + offset` read as the pin's `isOffset?`/`evalNat` do: a literal or numeral, `Nat.zero`,
/// `Nat.succ e` and `e + k` for a closed `k` (`HAdd.hAdd`, `Add.add` or `Nat.add` at `Nat`). The
/// base is `None` for a closed term.
fn nat_view(expr: &Expr, depth: usize) -> Option<(Option<Expr>, u64)> {
    if depth > DEPTH {
        return None;
    }
    if let ExprNode::Lit {
        literal: Literal::Nat(value),
    } = expr.node()
    {
        return value.to_u64().map(|value| (None, value));
    }
    if is_const(expr, &["Nat", "zero"]) {
        return Some((None, 0));
    }
    let (head, args) = spine(expr);
    let shifted = |base: &Expr, by: u64| -> Option<(Option<Expr>, u64)> {
        match nat_view(base, depth + 1) {
            Some((base, offset)) => Some((base, offset.checked_add(by)?)),
            None => Some((Some(base.clone()), by)),
        }
    };
    let closed = |term: &Expr| match nat_view(term, depth + 1) {
        Some((None, value)) => Some(value),
        _ => None,
    };
    let nat_args = |args: &[&Expr]| args.iter().all(|arg| is_const(arg, &["Nat"]));
    if is_const(head, &["Nat", "succ"]) && args.len() == 1 {
        return shifted(args[0], 1);
    }
    if is_const(head, &["OfNat", "ofNat"]) && args.len() == 3 && nat_args(&args[..1]) {
        return closed(args[1]).map(|value| (None, value));
    }
    let (left, right) = if is_const(head, &["HAdd", "hAdd"]) && args.len() == 6 {
        if !nat_args(&args[..3]) {
            return None;
        }
        (args[4], args[5])
    } else if is_const(head, &["Add", "add"]) && args.len() == 4 && nat_args(&args[..1]) {
        (args[2], args[3])
    } else if is_const(head, &["Nat", "add"]) && args.len() == 2 {
        (args[0], args[1])
    } else {
        return None;
    };
    let by = closed(right)?;
    shifted(left, by)
}

/// An offset term proper: a closed term or a positive offset (`isDefEqOffsetNat` compares these).
fn offset_term(expr: &Expr) -> Option<(Option<Expr>, u64)> {
    nat_view(expr, 0).filter(|(base, offset)| base.is_none() || *offset > 0)
}

/// A recursor major as the pin's `reduceRec` reads it after `cleanupNatOffsetMajor` (vendored
/// Lean/Meta/WHNF.lean:216-244): a closed term is its literal, and `a + k` with `k > 0` is
/// `Nat.succ a`, or `Nat.succ (a + (k-1))` built as `mkNatAdd` builds it. `None` for anything
/// else, which the caller reduces as before.
pub(super) fn offset_major(expr: &Expr) -> Option<Expr> {
    let nat = || Expr::const_(Name::from_components(["Nat"]), vec![]);
    let numeral = |value: u64| {
        let literal = nat_literal(value);
        Expr::app(
            Expr::app(
                Expr::app(
                    Expr::const_(
                        Name::from_components(["OfNat", "ofNat"]),
                        vec![Level::zero()],
                    ),
                    nat(),
                ),
                literal.clone(),
            ),
            Expr::app(
                Expr::const_(Name::from_components(["instOfNatNat"]), vec![]),
                literal,
            ),
        )
    };
    let succ = |term: Expr| {
        Expr::app(
            Expr::const_(Name::from_components(["Nat", "succ"]), vec![]),
            term,
        )
    };
    match offset_term(expr)? {
        (None, value) => Some(nat_literal(value)),
        (Some(base), 1) => Some(succ(base)),
        (Some(base), offset) => {
            let add = Expr::const_(
                Name::from_components(["HAdd", "hAdd"]),
                vec![Level::zero(), Level::zero(), Level::zero()],
            );
            let instance = Expr::app(
                Expr::app(
                    Expr::const_(Name::from_components(["instHAdd"]), vec![Level::zero()]),
                    nat(),
                ),
                Expr::const_(Name::from_components(["instAddNat"]), vec![]),
            );
            let sum = [nat(), nat(), nat(), instance, base, numeral(offset - 1)]
                .into_iter()
                .fold(add, Expr::app);
            Some(succ(sum))
        }
    }
}

fn without_zero(expr: Expr) -> Expr {
    match nat_view(&expr, 0) {
        Some((Some(base), 0)) => base,
        _ => expr,
    }
}

fn with_offset(base: Option<Expr>, offset: u64) -> Expr {
    match base {
        None => nat_literal(offset),
        Some(base) if offset == 0 => base,
        Some(base) => Expr::app(
            Expr::app(
                Expr::const_(Name::from_components(["Nat", "add"]), vec![]),
                base,
            ),
            nat_literal(offset),
        ),
    }
}

impl Model<'_> {
    /// Expose aliases without publishing assignments made by speculative reduction. Model
    /// variables remain neutral; spent work is retained even when the reducer refuses. Nat
    /// offsets keep the representation read by `shape`: ordinary native WHNF need not preserve
    /// the pin's `Nat.add` argument beneath a successor.
    fn reduce_head_at(
        &mut self,
        expression: &Expr,
        transparency: UnificationTransparency,
    ) -> Result<Expr, NatDefinitionElabError> {
        if nat_view(expression, 0).is_some() {
            return Ok(expression.clone());
        }
        let (head, arguments) = spine(expression);
        let may_reduce = match head.node() {
            ExprNode::LetE { .. } | ExprNode::MData { .. } | ExprNode::Proj { .. } => true,
            ExprNode::Lam { .. } => !arguments.is_empty(),
            ExprNode::FVar { id } => self
                .cx
                .txn
                .lctx
                .find(id)
                .is_some_and(|local| local.value.is_some()),
            ExprNode::Const { name, .. } => matches!(
                self.cx.txn.env.find(name),
                Some(ConstantInfo::Defn(_) | ConstantInfo::Rec(_) | ConstantInfo::Quot(_))
            ),
            _ => false,
        };
        if !may_reduce {
            return Ok(expression.clone());
        }
        let mut trial = self.cx.clone();
        let result: Result<Expr, NatDefinitionElabError> = (|| {
            let mut current = expression.clone();
            loop {
                let reduced = trial.whnf_with_transparency(&current, transparency, true)?;
                // A stored let value may still contain already assigned source metavariables.
                // Expose them before treating its head as stuck; newly revealed beta/iota
                // redexes use the same metered reducer and the same isolated assignments.
                let instantiated = trial.instantiate(&reduced)?;
                if instantiated == reduced {
                    return Ok(reduced);
                }
                current = instantiated;
            }
        })();
        self.cx.txn.budget.heartbeats_consumed = trial.txn.budget.heartbeats_consumed;
        result
    }

    fn reduce_head(&mut self, expression: &Expr) -> Result<Expr, NatDefinitionElabError> {
        let transparency = self
            .cx
            .ambient_transparency(UnificationTransparency::Default);
        self.reduce_head_at(expression, transparency)
    }

    fn reduce_head_default(&mut self, expression: &Expr) -> Result<Expr, NatDefinitionElabError> {
        self.reduce_head_at(expression, UnificationTransparency::Default)
    }

    /// `whnfD` folds a closed Nat offset even if its base needs delta or zeta reduction.
    /// An open offset must retain its original constructor argument for refinement paths.
    fn closed_nat(&mut self, expression: &Expr) -> Result<Option<u64>, NatDefinitionElabError> {
        let mut current = expression.clone();
        let mut total = 0u64;
        loop {
            self.cx.tick()?;
            current = self.reduce_head_default(&current)?;
            let Some((base, offset)) = nat_view(&current, 0) else {
                return Ok(None);
            };
            let Some(next) = total.checked_add(offset) else {
                return Ok(None);
            };
            total = next;
            match base {
                None => return Ok(Some(total)),
                Some(base) => current = base,
            }
        }
    }

    /// Absolute constructor applications collect their fields in telescope order. Relative
    /// heads are still unresolved at collection time: the pin visits their named values in
    /// written order, then positional values (`PatternVar.lean:processCtorApp`). This matters
    /// when an earlier variable's type would need a variable that has not entered scope yet.
    fn variable_order(
        &mut self,
        row: &[&Syntax],
    ) -> Result<HashMap<Name, usize>, NatDefinitionElabError> {
        let mut scan: Vec<_> = row.to_vec();
        let mut named = false;
        while let Some(syntax) = scan.pop() {
            self.cx.tick()?;
            if syntax.kind() == Some(&parser_kind(&["Term", "namedArgument"]))
                || syntax.kind() == Some(&parser_kind(&["Term", "structInst"]))
            {
                named = true;
                break;
            }
            if let Syntax::Node { args, .. } = syntax {
                scan.extend(args);
            }
        }
        if !named {
            return Ok(HashMap::new());
        }
        let mut order = HashMap::new();
        let mut pending: Vec<_> = row.iter().rev().copied().collect();
        while let Some(syntax) = pending.pop() {
            self.cx.tick()?;
            if let Some(inner) = parenthesized_inner(syntax)? {
                pending.push(inner);
                continue;
            }
            if let Some((name, _, inner)) = patterns::named::parts(syntax)? {
                let index = order.len();
                order.entry(name).or_insert(index);
                pending.push(inner);
                continue;
            }
            if let Some(record) = patterns::records::parts(syntax)? {
                pending.extend(record.fields.into_iter().rev().map(|(_, value)| value));
                continue;
            }
            if let Some(elements) = patterns::anonymous_elements(syntax)? {
                pending.extend(elements.into_iter().rev());
                continue;
            }
            let (head, arguments) = match syntax {
                Syntax::Node { kind, args, .. } if kind == &parser_kind(&["Term", "app"]) => {
                    let [head, arguments] = args.as_slice() else {
                        continue;
                    };
                    (
                        head,
                        expect_null_args(arguments, "constructor pattern arguments")?,
                    )
                }
                Syntax::Node { kind, args, .. }
                    if kind == &parser_kind(&["Term", "typeAscription"]) =>
                {
                    if let Some(pattern) = args.get(1) {
                        pending.push(pattern);
                    }
                    continue;
                }
                _ => (syntax, &[][..]),
            };
            if head.kind() == Some(&parser_kind(&["Term", "dotIdent"])) {
                let mut named = Vec::new();
                let mut positional = Vec::new();
                for argument in arguments {
                    self.cx.tick()?;
                    if let Some((_, value)) = patterns::arguments::named_argument(argument)? {
                        named.push(value);
                    } else if !application::is_ellipsis(argument) {
                        positional.push(argument);
                    }
                }
                named.extend(positional);
                pending.extend(named.into_iter().rev());
            } else if let Syntax::Ident { val, .. } = head {
                let resolved = self
                    .cx
                    .resolve_source_name(val)?
                    .unwrap_or_else(|| val.clone());
                if let Some(constructor) = self.constructor(&resolved) {
                    let arguments: Vec<_> = arguments.iter().collect();
                    let fields = patterns::arguments::normalize(self.cx, &arguments, &constructor)?;
                    pending.extend(
                        fields
                            .into_iter()
                            .skip(constructor.num_params as usize)
                            .flatten()
                            .rev(),
                    );
                } else if let Some(definition) = self.cx.pattern_definition(&resolved)? {
                    let arguments: Vec<_> = arguments.iter().collect();
                    let arguments = patterns::arguments::normalize_telescope(
                        self.cx,
                        &arguments,
                        &definition.base.type_,
                        false,
                    )?;
                    let mut type_ = definition.base.type_.clone();
                    let mut accessible = Vec::new();
                    for argument in arguments {
                        self.cx.tick()?;
                        let ExprNode::ForallE {
                            binder_info, body, ..
                        } = type_.node()
                        else {
                            return Err(failure(SourceInferenceError::Scope));
                        };
                        if *binder_info == BinderInfo::Default {
                            accessible.extend(argument);
                        }
                        type_ = body.clone();
                    }
                    pending.extend(accessible.into_iter().rev());
                } else if arguments.is_empty()
                    && !matches!(val.to_display_string().as_str(), "true" | "false")
                {
                    let index = order.len();
                    order.entry(val.clone()).or_insert(index);
                }
            }
        }
        Ok(order)
    }

    fn variable_scope(
        &mut self,
        variables: &Variables,
    ) -> Result<Option<(String, String)>, NatDefinitionElabError> {
        if variables.order.is_empty() {
            return Ok(None);
        }
        for (name, type_) in &variables.types {
            self.cx.tick()?;
            let Some(position) = variables.order.get(name) else {
                continue;
            };
            let Some(type_) = self.inst(type_, 0)? else {
                continue;
            };
            let mut pending = vec![type_.clone()];
            while let Some(part) = pending.pop() {
                self.cx.tick()?;
                // Use the ordinary metered transparency policy, without publishing any
                // assignments a pending instance in the caller could make during reduction.
                // Model variables are neutral to this reducer. Charge speculative work even
                // on refusal; a bound or an opaque family never grants capture permission.
                let part = if matches!(
                    part.node(),
                    ExprNode::App { .. }
                        | ExprNode::Const { .. }
                        | ExprNode::LetE { .. }
                        | ExprNode::MData { .. }
                        | ExprNode::Proj { .. }
                ) {
                    let mut reduction = self.cx.clone();
                    let result = reduction.whnf(&part);
                    self.cx.txn.budget.heartbeats_consumed =
                        reduction.txn.budget.heartbeats_consumed;
                    result?
                } else {
                    part
                };
                match part.node() {
                    ExprNode::App { f, a } => {
                        pending.push(f.clone());
                        pending.push(a.clone());
                    }
                    ExprNode::ForallE {
                        binder_type, body, ..
                    }
                    | ExprNode::Lam {
                        binder_type, body, ..
                    } => {
                        pending.push(binder_type.clone());
                        pending.push(body.clone());
                    }
                    ExprNode::Proj { expr, .. } => pending.push(expr.clone()),
                    ExprNode::FVar { id } => {
                        let Some(dependency) = self.names.get(id) else {
                            continue;
                        };
                        if !variables
                            .order
                            .get(dependency)
                            .is_some_and(|order| order >= position)
                        {
                            continue;
                        }
                        // The variable's type hole predates this local even when that local
                        // is a proof. Proof irrelevance cannot extend a metavariable's scope.
                        return Ok(Some((
                            format!("?{}.type", name.to_display_string()),
                            self.render(&type_, 0)?,
                        )));
                    }
                    _ => {}
                }
            }
        }
        Ok(None)
    }

    fn run(
        &mut self,
        discriminants: &[(Expr, Expr)],
        alternatives: &[Syntax],
        strict: bool,
    ) -> Result<Option<(String, String)>, NatDefinitionElabError> {
        // Unfolding changes syntax, so a definition pattern cannot rely on the
        // old model's unknown-as-fallback convention to erase its source type.
        let unknown = || {
            if strict {
                Err(patterns::definitions::unsupported(
                    "the original definition-pattern typing obligation is outside the supported model",
                ))
            } else {
                Ok(None)
            }
        };
        // Each `|`-separated group of patterns is an alternative of its own (`expandMatchAlts?`).
        let mut rows = Vec::new();
        for alternative in alternatives {
            self.cx.tick()?;
            let Syntax::Node { kind, args, .. } = alternative else {
                return unknown();
            };
            if kind != &parser_kind(&["Term", "matchAlt"]) || args.len() != 4 {
                return unknown();
            }
            let Syntax::Node { args: groups, .. } = &args[1] else {
                return unknown();
            };
            for group in groups {
                if matches!(group, Syntax::Atom { val, .. } if val == "|") {
                    continue;
                }
                let Syntax::Node { args: elements, .. } = group else {
                    return unknown();
                };
                let row: Vec<&Syntax> = elements.iter().step_by(2).collect();
                if row.len() != discriminants.len() {
                    return unknown();
                }
                rows.push(row);
            }
        }
        let mut discrs = Vec::new();
        for (value, type_) in discriminants {
            self.cx.tick()?;
            let value = self.cx.instantiate(value)?;
            let type_ = self.cx.instantiate(type_)?;
            if value.has_expr_mvar() || type_.has_expr_mvar() || type_.has_loose_bvars() {
                return unknown();
            }
            // Earlier discriminants are abstracted in this one's type: a local
            // by exact fvar substitution, and a non-local term via `kabstract`
            // (`abstract_term`) whenever its head appears in `slot` (e.g.
            // `match System.Platform.numBits, System.Platform.numBits_eq`).
            let mut slot = type_.clone();
            for earlier in &discrs {
                let Discriminant {
                    value: earlier_value,
                    placeholder,
                    ..
                } = earlier;
                slot = match earlier_value.node() {
                    ExprNode::FVar { id } => {
                        replace_fvar(&slot, id, &Expr::fvar(placeholder.clone()))?
                    }
                    _ if !mentions_head(&slot, earlier_value) => slot,
                    _ => match self.abstract_term(&slot, earlier_value, placeholder, 0)? {
                        Some(abstracted) => abstracted,
                        None => return unknown(),
                    },
                };
            }
            let placeholder = self.fresh_id("d");
            discrs.push(Discriminant {
                value,
                type_,
                slot,
                placeholder,
            });
        }
        let mut prefix = 0;
        let mut first: Option<(String, String)> = None;
        for _ in 0..ROUNDS {
            self.cx.tick()?;
            match self.round(&discrs, prefix, &rows)? {
                Round::Accepted => return Ok(None),
                Round::Unknown => return unknown(),
                // An error thrown in `elabPatterns` (no path, or the retry failing) leaves the
                // loop as itself; only the loop's own stops rethrow the first one (`throwEx`).
                Round::Refused(mismatch) => return Ok(Some(mismatch)),
                Round::Refine {
                    pattern,
                    path,
                    mismatch,
                } => {
                    first.get_or_insert(mismatch.clone());
                    // The discriminant the failing pattern belongs to, by position.
                    let Some(owner) = discrs.get(pattern) else {
                        return unknown();
                    };
                    let index = match self.index_to_include(&owner.type_.clone(), &path)? {
                        Ok(Some(index)) => index,
                        Ok(None) => return Ok(Some(first.unwrap_or(mismatch))),
                        Err(Stop::Unknown) | Err(Stop::Mismatch(..)) => return unknown(),
                    };
                    for discr in &discrs {
                        match self.discr_matches_index(&discr.value, &index)? {
                            Answer::Yes => return Ok(Some(first.unwrap_or(mismatch))),
                            Answer::Unknown => return unknown(),
                            Answer::No => {}
                        }
                    }
                    // `collectDeps` would add locals whose types depend on the index; they are
                    // outside the model.
                    if let ExprNode::FVar { id } = index.node()
                        && self.has_dependents(id, &discrs)?
                    {
                        return unknown();
                    }
                    // `updateMatchType`: abstract the index in every slot, then prepend it.
                    let placeholder = self.fresh_id("d");
                    let mut updated = Vec::new();
                    for discr in &discrs {
                        let slot = match index.node() {
                            ExprNode::FVar { id } => {
                                replace_fvar(&discr.slot, id, &Expr::fvar(placeholder.clone()))?
                            }
                            _ => match self.abstract_term(&discr.slot, &index, &placeholder, 0)? {
                                Some(slot) => slot,
                                None => return unknown(),
                            },
                        };
                        updated.push(Discriminant {
                            slot,
                            ..discr.clone()
                        });
                    }
                    if let ExprNode::FVar { id } = index.node()
                        && let Some(name) =
                            self.cx.txn.lctx.find(id).map(|decl| decl.user_name.clone())
                    {
                        self.names.insert(placeholder.clone(), name);
                    }
                    let mut next = vec![Discriminant {
                        value: index.clone(),
                        // Only its hole pattern meets this slot, which assigns anything.
                        type_: Expr::sort(Level::zero()),
                        slot: Expr::sort(Level::zero()),
                        placeholder,
                    }];
                    next.extend(updated);
                    discrs = next;
                    prefix += 1;
                }
            }
        }
        unknown()
    }

    /// One pass of `elabMatchAltViews`'s loop over every alternative; the first `prefix`
    /// discriminants are refinement indices, whose patterns are holes.
    fn round(
        &mut self,
        discrs: &[Discriminant],
        prefix: usize,
        rows: &[Vec<&Syntax>],
    ) -> Result<Round, NatDefinitionElabError> {
        for row in rows {
            self.assigned.clear();
            self.definition_obligations.clear();
            self.source_holes.clear();
            let mut values: Vec<(FVarId, Expr)> = Vec::new();
            let mut variables = Variables {
                order: self.variable_order(row)?,
                ..Variables::default()
            };
            for (position, discr) in discrs.iter().enumerate() {
                self.cx.tick()?;
                let mut expected = discr.slot.clone();
                for (placeholder, value) in &values {
                    expected = replace_fvar(&expected, placeholder, value)?;
                }
                let expected = self.inst(&expected, 0)?;
                let Some(expected) = expected else {
                    return Ok(Round::Unknown);
                };
                if position < prefix {
                    let hole = self.fresh_mvar();
                    values.push((discr.placeholder.clone(), hole));
                    continue;
                }
                let syntax = row[position - prefix];
                let saved = (
                    self.assigned.clone(),
                    variables.clone(),
                    self.definition_obligations.clone(),
                );
                match self.pattern(syntax, &expected, true, &mut variables, 0)? {
                    Ok((value, _)) => {
                        if let Some(mismatch) = self.variable_scope(&variables)? {
                            return Ok(Round::Refused(mismatch));
                        }
                        values.push((discr.placeholder.clone(), value));
                        continue;
                    }
                    Err(Stop::Unknown) => return Ok(Round::Unknown),
                    Err(Stop::Mismatch(actual, wanted)) => {
                        (self.assigned, variables, self.definition_obligations) = saved;
                        let mismatch = (actual, wanted);
                        // Elaborate again against the type with its indices erased
                        // (`eraseIndices`), not requiring the type to match, and look for a path.
                        let Some(erased) = self.erase_indices(&expected, 0)? else {
                            return Ok(Round::Unknown);
                        };
                        let mut retry_variables = variables.clone();
                        let (_, type_) =
                            match self.pattern(syntax, &erased, false, &mut retry_variables, 0)? {
                                Ok(typed) => typed,
                                Err(Stop::Unknown) => return Ok(Round::Unknown),
                                Err(Stop::Mismatch(..)) => return Ok(Round::Refused(mismatch)),
                            };
                        let Some(type_) = self.inst(&type_, 0)? else {
                            return Ok(Round::Unknown);
                        };
                        return Ok(match self.type_path(&type_, &expected, 0)? {
                            Path::Found(path) => Round::Refine {
                                pattern: position,
                                path,
                                mismatch,
                            },
                            Path::None => Round::Refused(mismatch),
                            Path::Unknown => Round::Unknown,
                        });
                    }
                }
            }
            self.check_definition_obligations(&variables)?;
        }
        Ok(Round::Accepted)
    }

    fn fresh_id(&mut self, kind: &str) -> FVarId {
        self.next += 1;
        FVarId(Name::num(
            Name::from_components(["_fln_pin_pattern", kind]),
            self.next,
        ))
    }

    fn fresh_mvar(&mut self) -> Expr {
        self.next += 1;
        Expr::mvar(MVarId(Name::num(
            Name::from_components(["_fln_pin_pattern", "m"]),
            self.next,
        )))
    }

    fn fresh_placeholder(&mut self) -> Expr {
        self.next += 1;
        let id = Name::num(Name::from_components(["_fln_pin_pattern", "o"]), self.next);
        self.placeholders.insert(id.clone());
        Expr::mvar(MVarId(id))
    }

    fn placeholder(&self, expr: &Expr) -> bool {
        matches!(expr.node(), ExprNode::MVar { id } if self.placeholders.contains(&id.0))
    }

    /// A term that no reduction or assignment turns into anything else: a literal, a rigid
    /// local, a constructor or type application, a Nat offset.
    fn rigid_term(&self, expr: &Expr) -> bool {
        if offset_term(expr).is_some() {
            return true;
        }
        match expr.node() {
            ExprNode::Lit { .. } => return true,
            ExprNode::FVar { id } => return self.rigid(id),
            _ => {}
        }
        let (head, _) = spine(expr);
        const_name(head).is_some_and(|name| self.rigid_head(name))
    }

    /// `stuck` is an unassigned metavariable applied to terms; against a rigid `other` the pin's
    /// unifier fails (application mode only).
    fn stuck_against(&self, stuck: &Expr, other: &Expr) -> Option<Answer> {
        let (head, args) = spine(stuck);
        if args.is_empty() || self.model_mvar(head).is_none() {
            return None;
        }
        Some(if self.rigid_term(other) {
            Answer::No
        } else {
            Answer::Unknown
        })
    }

    /// Whether the pin's first-order approximation (`processAssignmentFOApprox`) may still solve
    /// `?f a₁ … aₙ =?= g b₁ … bₘ`: it matches the arguments from the right (`aᵢ =?= bᵢ`), then the
    /// head against the rest (`?f =?= g b₁ … bₘ₋ₙ`). It needs `m ≥ n` and no certainly unequal
    /// pair: `pure 5 : Option Nat` is `?f ?α =?= Option Nat`, `?f := Option`.
    fn first_order_approximable(
        &mut self,
        stuck: &Expr,
        wanted: &Expr,
    ) -> Result<bool, NatDefinitionElabError> {
        let (_, arguments) = spine(stuck);
        let (_, wanted_arguments) = spine(wanted);
        if wanted_arguments.len() < arguments.len() {
            return Ok(false);
        }
        let saved = self.assigned.clone();
        for (argument, wanted) in arguments.iter().rev().zip(wanted_arguments.iter().rev()) {
            if self.compare(argument, wanted, 0)? == Answer::No {
                self.assigned = saved;
                return Ok(false);
            }
        }
        self.assigned = saved;
        Ok(true)
    }

    fn model_mvar(&self, expr: &Expr) -> Option<Name> {
        let ExprNode::MVar { id } = expr.node() else {
            return None;
        };
        (id.0.parent() == Name::from_components(["_fln_pin_pattern", "m"])
            && !self.assigned.contains_key(&id.0))
        .then(|| id.0.clone())
    }

    /// A pattern variable, a placeholder, or a local of the enclosing context with no value:
    /// none can be assigned or unfolded.
    fn rigid(&self, id: &FVarId) -> bool {
        id.0.parent().parent() == Name::from_components(["_fln_pin_pattern"])
            || self
                .cx
                .txn
                .lctx
                .find(id)
                .is_some_and(|decl| decl.value.is_none())
    }

    fn constructor(&self, name: &Name) -> Option<fln_env::constants::ConstructorVal> {
        match self.cx.txn.env.find(name) {
            Some(ConstantInfo::Ctor(constructor)) => Some(constructor.clone()),
            _ => None,
        }
    }

    fn inductive(&self, name: &Name) -> Option<fln_env::constants::InductiveVal> {
        match self.cx.txn.env.find(name) {
            Some(ConstantInfo::Induct(inductive)) => Some(inductive.clone()),
            _ => None,
        }
    }

    /// A constant that never unfolds and is injective: a constructor or an inductive type.
    fn rigid_head(&self, name: &Name) -> bool {
        self.constructor(name).is_some() || self.inductive(name).is_some()
    }

    /// The model's metavariables replaced by their assignments; `None` past the depth bound.
    fn inst(&mut self, expr: &Expr, depth: usize) -> Result<Option<Expr>, NatDefinitionElabError> {
        self.cx.tick()?;
        if depth > DEPTH {
            return Ok(None);
        }
        if !expr.has_expr_mvar() {
            return Ok(Some(expr.clone()));
        }
        Ok(Some(match expr.node() {
            ExprNode::MVar { id } => match self.assigned.get(&id.0).cloned() {
                Some(value) => return self.inst(&value, depth + 1),
                None => expr.clone(),
            },
            ExprNode::App { f, a } => {
                let (Some(f), Some(a)) = (self.inst(f, depth + 1)?, self.inst(a, depth + 1)?)
                else {
                    return Ok(None);
                };
                Expr::app(f, a)
            }
            ExprNode::Lam {
                binder_name,
                binder_type,
                body,
                binder_info,
            } => {
                let (Some(binder_type), Some(body)) = (
                    self.inst(binder_type, depth + 1)?,
                    self.inst(body, depth + 1)?,
                ) else {
                    return Ok(None);
                };
                Expr::lam(binder_name.clone(), binder_type, body, *binder_info)
            }
            ExprNode::ForallE {
                binder_name,
                binder_type,
                body,
                binder_info,
            } => {
                let (Some(binder_type), Some(body)) = (
                    self.inst(binder_type, depth + 1)?,
                    self.inst(body, depth + 1)?,
                ) else {
                    return Ok(None);
                };
                Expr::forall_e(binder_name.clone(), binder_type, body, *binder_info)
            }
            ExprNode::LetE {
                decl_name,
                type_,
                value,
                body,
                non_dep,
            } => {
                let (Some(type_), Some(value), Some(body)) = (
                    self.inst(type_, depth + 1)?,
                    self.inst(value, depth + 1)?,
                    self.inst(body, depth + 1)?,
                ) else {
                    return Ok(None);
                };
                Expr::let_e(decl_name.clone(), type_, value, body, *non_dep)
            }
            ExprNode::MData { data, expr } => {
                let Some(expr) = self.inst(expr, depth + 1)? else {
                    return Ok(None);
                };
                Expr::mdata(data.clone(), expr)
            }
            ExprNode::Proj {
                struct_name,
                idx,
                expr,
            } => {
                let Some(expr) = self.inst(expr, depth + 1)? else {
                    return Ok(None);
                };
                Expr::proj(struct_name.clone(), *idx, expr)
            }
            _ => return Ok(None),
        }))
    }

    /// `isDefEq` with assignment of the model's metavariables; a `No` or `Unknown` keeps no
    /// assignment it made (`checkpointDefEq`).
    fn def_eq(&mut self, left: &Expr, right: &Expr) -> Result<Answer, NatDefinitionElabError> {
        let saved = self.assigned.clone();
        let answer = self.compare(left, right, 0)?;
        if answer != Answer::Yes {
            self.assigned = saved;
        }
        Ok(answer)
    }

    /// Compare an existing source discriminant against a candidate refinement
    /// index (`Match.lean:936`). Both terms come from the source environment
    /// without model metavariables or placeholders, so when the lightweight
    /// pattern comparer returns `Unknown` (e.g. a local `b` vs `b.val`), fall
    /// back to a rolled-back trial in the full source unifier.
    fn discr_matches_index(
        &mut self,
        discr: &Expr,
        index: &Expr,
    ) -> Result<Answer, NatDefinitionElabError> {
        match self.def_eq(discr, index)? {
            Answer::Yes => Ok(Answer::Yes),
            Answer::No => Ok(Answer::No),
            Answer::Unknown => self.closed_source_def_eq(discr, index),
        }
    }

    fn closed_source_def_eq(
        &mut self,
        left: &Expr,
        right: &Expr,
    ) -> Result<Answer, NatDefinitionElabError> {
        if left.has_expr_mvar()
            || right.has_expr_mvar()
            || has_model_fvar(left)
            || has_model_fvar(right)
        {
            return Ok(Answer::Unknown);
        }
        let mut trial = self.cx.clone();
        let equal = trial.coercion_eq(left, right);
        self.cx.txn.budget.heartbeats_consumed = trial.txn.budget.heartbeats_consumed;
        Ok(if equal? { Answer::Yes } else { Answer::No })
    }

    fn compare(
        &mut self,
        left: &Expr,
        right: &Expr,
        depth: usize,
    ) -> Result<Answer, NatDefinitionElabError> {
        self.cx.tick()?;
        if depth > DEPTH {
            return Ok(Answer::Unknown);
        }
        let (Some(left), Some(right)) = (self.inst(left, 0)?, self.inst(right, 0)?) else {
            return Ok(Answer::Unknown);
        };
        // `e + 0` reduces to `e` (`Nat.add`'s zero case), the shape `whnfD` leaves under a
        // `Nat.succ` it peeled from `e + 1`; a head lambda's application reduces (`whnfCore`).
        let (left, right) = (without_zero(beta(left, 0)?), without_zero(beta(right, 0)?));
        if left == right {
            return Ok(Answer::Yes);
        }
        if let Some(id) = self.model_mvar(&left) {
            return Ok(self.assign(id, &right));
        }
        if let Some(id) = self.model_mvar(&right) {
            return Ok(self.assign(id, &left));
        }
        // A postponed argument's placeholder is assigned by nothing here, so it never meets a
        // rigid term.
        if self.placeholder(&left) || self.placeholder(&right) {
            let other = if self.placeholder(&left) {
                &right
            } else {
                &left
            };
            return Ok(if self.rigid_term(other) {
                Answer::No
            } else {
                Answer::Unknown
            });
        }
        if self.applications
            && let Some(answer) = self
                .stuck_against(&left, &right)
                .or_else(|| self.stuck_against(&right, &left))
        {
            return Ok(answer);
        }
        // The pattern replay follows source transparency before deciding that two rigid
        // indices cannot unify. R1's separately measured application model stays unchanged.
        if !self.applications {
            let reduced_left = self.reduce_head(&left)?;
            let reduced_right = self.reduce_head(&right)?;
            if reduced_left != left || reduced_right != right {
                return self.compare(&reduced_left, &reduced_right, depth + 1);
            }
        }
        // `isDefEqOffsetNat`: two offset terms compare by their bases once the common offset
        // is cancelled; a smaller literal than the offset is never equal.
        if let (Some((left_base, left_offset)), Some((right_base, right_offset))) =
            (offset_term(&left), offset_term(&right))
        {
            return match (left_base, right_base) {
                (None, None) => Ok(if left_offset == right_offset {
                    Answer::Yes
                } else {
                    Answer::No
                }),
                (Some(base), None) => match right_offset.checked_sub(left_offset) {
                    Some(rest) => self.compare(&base, &nat_literal(rest), depth + 1),
                    None => Ok(Answer::No),
                },
                (None, Some(base)) => match left_offset.checked_sub(right_offset) {
                    Some(rest) => self.compare(&nat_literal(rest), &base, depth + 1),
                    None => Ok(Answer::No),
                },
                (Some(left_base), Some(right_base)) => {
                    let common = left_offset.min(right_offset);
                    self.compare(
                        &with_offset(Some(left_base), left_offset - common),
                        &with_offset(Some(right_base), right_offset - common),
                        depth + 1,
                    )
                }
            };
        }
        match (left.node(), right.node()) {
            (ExprNode::FVar { id: x }, ExprNode::FVar { id: y }) => {
                return Ok(if self.rigid(x) && self.rigid(y) {
                    Answer::No
                } else {
                    Answer::Unknown
                });
            }
            (ExprNode::FVar { id }, _) => {
                let answer = self.rigid_against(id, &right);
                if answer != Answer::Unknown {
                    return Ok(answer);
                }
                return self.closed_source_def_eq(&left, &right);
            }
            (_, ExprNode::FVar { id }) => {
                let answer = self.rigid_against(id, &left);
                if answer != Answer::Unknown {
                    return Ok(answer);
                }
                return self.closed_source_def_eq(&left, &right);
            }
            (
                ExprNode::Lit {
                    literal: Literal::Str(_),
                },
                ExprNode::Lit {
                    literal: Literal::Str(_),
                },
            ) => return Ok(Answer::No),
            (
                ExprNode::Proj {
                    struct_name: left_struct,
                    idx: left_idx,
                    expr: left_expr,
                },
                ExprNode::Proj {
                    struct_name: right_struct,
                    idx: right_idx,
                    expr: right_expr,
                },
            ) if left_struct == right_struct && left_idx == right_idx => {
                if self.compare(left_expr, right_expr, depth + 1)? == Answer::Yes {
                    return Ok(Answer::Yes);
                }
                // A discriminant placeholder (`_fln_pin_pattern.d`) stands for
                // a bound variable in `matchType`, never definitionally equal
                // to a closed source local (matching `kabstract`'s `!hasLooseBVars`).
                if has_model_placeholder(left_expr) != has_model_placeholder(right_expr) {
                    return Ok(Answer::No);
                }
                return Ok(Answer::Unknown);
            }
            _ => {}
        }
        let (left_head, left_args) = spine(&left);
        let (right_head, right_args) = spine(&right);
        let (Some(left_name), Some(right_name)) = (const_name(left_head), const_name(right_head))
        else {
            return Ok(Answer::Unknown);
        };
        if !self.rigid_head(left_name) || !self.rigid_head(right_name) {
            return Ok(Answer::Unknown);
        }
        // A Nat literal against a constructor of Nat went through the offset comparison.
        if left_name != right_name || left_args.len() != right_args.len() {
            return Ok(Answer::No);
        }
        let mut answer = Answer::Yes;
        for (left, right) in left_args.into_iter().zip(right_args) {
            match self.compare(left, right, depth + 1)? {
                Answer::Yes => {}
                Answer::No => return Ok(Answer::No),
                Answer::Unknown => answer = Answer::Unknown,
            }
        }
        Ok(answer)
    }

    /// A rigid local against a term: never equal to a literal, a positive offset or a
    /// constructor or type application, since none reduces to a local.
    fn rigid_against(&self, id: &FVarId, other: &Expr) -> Answer {
        if !self.rigid(id) {
            return Answer::Unknown;
        }
        if offset_term(other).is_some() {
            return Answer::No;
        }
        let (head, _) = spine(other);
        match const_name(head) {
            Some(name) if self.rigid_head(name) => Answer::No,
            _ => Answer::Unknown,
        }
    }

    fn assign(&mut self, id: Name, value: &Expr) -> Answer {
        if value.has_loose_bvars() || occurs(&id, value, 0) != Some(false) {
            return Answer::Unknown;
        }
        self.assigned.insert(id, value.clone());
        Answer::Yes
    }

    /// Elaborate one pattern against `expected`: its value and type. `ensure` is the pin's
    /// `elabTermEnsuringType` (a top-level pattern's first attempt); its retry against erased
    /// indices does not require the type to match.
    fn pattern(
        &mut self,
        syntax: &Syntax,
        expected: &Expr,
        ensure: bool,
        variables: &mut Variables,
        depth: usize,
    ) -> Step<(Expr, Expr)> {
        self.cx.tick()?;
        if depth > DEPTH {
            return Ok(Err(Stop::Unknown));
        }
        // Parentheses and aliases are transparent syntax, not recursive type
        // structure. Spending the model's depth on them would let a long alias
        // chain hide an otherwise decidable dependent-pattern mismatch behind
        // Unknown. Peel them iteratively, still charging every wrapper.
        let mut syntax = syntax;
        loop {
            self.cx.tick()?;
            if let Some(inner) = parenthesized_inner(syntax)? {
                syntax = inner;
                continue;
            }
            if let Some((name, eq_name, inner)) = patterns::named::parts(syntax)? {
                // The real matrix binds the alias to its checked receiver. It
                // is not a fresh unification variable or a wildcard payload.
                if variables.values.contains_key(&name)
                    || eq_name
                        .as_ref()
                        .is_some_and(|eq| eq == &name || variables.values.contains_key(eq))
                {
                    return Ok(Err(Stop::Unknown));
                }
                let id = self.fresh_id("v");
                self.names.insert(id.clone(), name.clone());
                variables.types.push((name.clone(), expected.clone()));
                variables.witness.push(WitnessLocal {
                    name: name.clone(),
                    id: id.clone(),
                    value: Expr::fvar(id.clone()),
                    type_: expected.clone(),
                    hole: false,
                });
                variables.values.insert(name, Expr::fvar(id));
                syntax = inner;
                continue;
            }
            break;
        }
        if let Some((inner, Some(ty_stx))) = patterns::named::typed_pattern_parts(syntax)? {
            let Some(expected) = self.inst(expected, 0)? else {
                return Ok(Err(Stop::Unknown));
            };
            let expected = self.reduce_head(&expected)?;
            let (head, _) = spine(&expected);
            if let Some(target_family) = const_name(head)
                && self.inductive(target_family).is_some()
            {
                let tags = crate::match_pattern::read(&self.cx.txn.env)
                    .map_err(scope::executable::match_pattern_error)?;
                if let Some(coerced) =
                    self.cx
                        .expand_coercion_pattern(syntax, &expected, target_family, &tags)?
                {
                    return self.pattern(&coerced, &expected, ensure, variables, depth + 1);
                }
            }
            if let Some(ascribed_ty) = self
                .cx
                .pattern_column_trial(|trial| trial.type_term(ty_stx))?
                && self.def_eq(&ascribed_ty, &expected)? == Answer::Yes
            {
                return self.pattern(inner, &expected, ensure, variables, depth + 1);
            }
            return Ok(Err(Stop::Unknown));
        }
        if syntax.kind() == Some(&Name::from_components(["term-_"]))
            && let Some(expected) = self.inst(expected, 0)?
        {
            let expected = self.reduce_head(&expected)?;
            let (head, _) = spine(&expected);
            if let Some(target_family) = const_name(head)
                && self.inductive(target_family).is_some()
            {
                let tags = crate::match_pattern::read(&self.cx.txn.env)
                    .map_err(scope::executable::match_pattern_error)?;
                if let Some(coerced) =
                    self.cx
                        .expand_neg_coercion_pattern(syntax, &expected, target_family, &tags)?
                {
                    return self.pattern(&coerced, &expected, ensure, variables, depth + 1);
                }
            }
        }
        let hole = parser_kind(&["Term", "hole"]);
        let synthetic = parser_kind(&["Term", "syntheticHole"]);
        if matches!(syntax.kind(), Some(kind) if kind == &hole || kind == &synthetic) {
            let value = self.fresh_mvar();
            if self.verify_definitions {
                let name = self.witness_hole(value.clone(), expected.clone(), variables)?;
                self.source_holes.insert(syntax_address(syntax), name);
            }
            return Ok(Ok((value, expected.clone())));
        }
        if let Some(record) = patterns::records::parts(syntax)? {
            let Some(expected) = self.inst(expected, 0)? else {
                return Ok(Err(Stop::Unknown));
            };
            // A record alias must not hide a written-order scope error.
            let expected = self.reduce_head(&expected)?;
            let (head, _) = spine(&expected);
            let Some(family) = const_name(head) else {
                return Ok(Err(Stop::Unknown));
            };
            let labels = record
                .fields
                .iter()
                .map(|(name, _)| name.clone())
                .collect::<Vec<_>>();
            let paths = self
                .cx
                .record_pattern_paths(&expected, &labels, record.ellipsis)?;
            let Some(info) = self.inductive(family) else {
                return Ok(Err(Stop::Unknown));
            };
            let [constructor] = info.ctors.as_slice() else {
                return Ok(Err(Stop::Unknown));
            };
            let constructor = constructor.clone();
            let arguments = self
                .cx
                .record_pattern_model_arguments(&record.fields, &paths)?;
            let arguments = arguments.iter().collect::<Vec<_>>();
            return self.application(
                (&constructor, false),
                &arguments,
                &expected,
                ensure,
                variables,
                depth,
            );
        }
        if let Some(elements) = patterns::anonymous_elements(syntax)? {
            let Some(expected) = self.inst(expected, 0)? else {
                return Ok(Err(Stop::Unknown));
            };
            let expected = self.reduce_head(&expected)?;
            let (head, _) = spine(&expected);
            let Some(family) = const_name(head) else {
                return Ok(Err(Stop::Unknown));
            };
            let Some(info) = self.inductive(family) else {
                return Ok(Err(Stop::Unknown));
            };
            let [constructor] = info.ctors.as_slice() else {
                return Ok(Err(Stop::Unknown));
            };
            let constructor = constructor.clone();
            let Some(ctor_info) = self.constructor(&constructor) else {
                return Ok(Err(Stop::Unknown));
            };
            let explicit = anonymous_ctor::explicit_fields(&ctor_info)?;
            if elements.len() > explicit && explicit >= 1 {
                if explicit == 1
                    && (depth >= 16
                        || super::matching::single_explicit_field_head(&ctor_info) == Some(family))
                {
                    return Ok(Err(Stop::Unknown));
                }
                let Syntax::Node { args, .. } = syntax else {
                    return Ok(Err(Stop::Unknown));
                };
                let items = expect_null_args(&args[1], "anonymous constructor fields")?;
                let nested = anonymous_ctor::nest_fields(items, explicit);
                return self.pattern(&nested, &expected, ensure, variables, depth + 1);
            }
            return self.application(
                (&constructor, false),
                &elements,
                &expected,
                ensure,
                variables,
                depth,
            );
        }
        if syntax.kind() == Some(&Name::from_components(["num"])) {
            // A numeral is `OfNat.ofNat ?α n ?inst`; only at `Nat` is its value known here.
            let Syntax::Node { args, .. } = syntax else {
                return Ok(Err(Stop::Unknown));
            };
            let [Syntax::Atom { val, .. }] = args.as_slice() else {
                return Ok(Err(Stop::Unknown));
            };
            let Some(expected) = self.inst(expected, 0)? else {
                return Ok(Err(Stop::Unknown));
            };
            let expected = self.reduce_head(&expected)?;
            if const_name(&expected) != Some(&nat()) {
                return Ok(Err(Stop::Unknown));
            }
            let Ok(Literal::Nat(value)) = decode_natural(val) else {
                return Ok(Err(Stop::Unknown));
            };
            return Ok(Ok((Expr::lit(Literal::Nat(value)), expected)));
        }
        if let Syntax::Node { kind, args, .. } = syntax
            && (kind == &parser_kind(&["Term", "flnLitZero"])
                || kind == &parser_kind(&["Term", "flnIntLitZero"]))
            && args.is_empty()
        {
            return self.application(
                (&Name::from_components(["Nat", "zero"]), false),
                &[],
                expected,
                ensure,
                variables,
                depth,
            );
        }
        if let Syntax::Node { kind, args, .. } = syntax
            && kind == &parser_kind(&["Term", "flnOffsetSucc"])
            && let [inner] = args.as_slice()
        {
            return self.application(
                (&Name::from_components(["Nat", "succ"]), false),
                &[inner],
                expected,
                ensure,
                variables,
                depth,
            );
        }
        if let Syntax::Node { kind, args, .. } = syntax
            && kind == &parser_kind(&["Term", "flnIntNatCast"])
            && let [inner] = args.as_slice()
        {
            return self.application(
                (&Name::from_components(["Int", "ofNat"]), false),
                &[inner],
                expected,
                ensure,
                variables,
                depth,
            );
        }
        if let Syntax::Node { kind, args, .. } = syntax
            && kind == &parser_kind(&["Term", "flnIntNegNatCast"])
            && let [inner] = args.as_slice()
        {
            return self.application(
                (&Name::from_components(["Int", "negSucc"]), false),
                &[inner],
                expected,
                ensure,
                variables,
                depth,
            );
        }
        let (head, arguments, explicit) = patterns::definitions::application_parts(syntax)?;
        let constructor = match head {
            Syntax::Node { kind, args, .. } if kind == &parser_kind(&["Term", "dotIdent"]) => {
                let [_, Syntax::Ident { val, .. }] = args.as_slice() else {
                    return Ok(Err(Stop::Unknown));
                };
                // `.c` names a constructor of the expected type's family.
                let Some(expected) = self.inst(expected, 0)? else {
                    return Ok(Err(Stop::Unknown));
                };
                let expected = self.reduce_head(&expected)?;
                let (family, _) = spine(&expected);
                match const_name(family).filter(|name| self.inductive(name).is_some()) {
                    Some(family) => {
                        let written = self.cx.source_scope.user_name(family).append_core(val);
                        self.inductive(family)
                            .and_then(|info| {
                                info.ctors
                                    .into_iter()
                                    .find(|name| self.cx.source_scope.user_name(name) == written)
                            })
                            .unwrap_or(written)
                    }
                    None => return Ok(Err(Stop::Unknown)),
                }
            }
            Syntax::Ident { val, .. } => {
                let Ok(resolved) = self.cx.resolve_source_name(val) else {
                    return Ok(Err(Stop::Unknown));
                };
                let resolved = resolved.unwrap_or_else(|| val.clone());
                if self.constructor(&resolved).is_some()
                    || self.cx.pattern_definition(&resolved)?.is_some()
                {
                    resolved
                } else if matches!(val.to_display_string().as_str(), "true" | "false") {
                    Name::from_components(["Bool"]).append_core(val)
                } else if arguments.is_empty() && !val.is_anonymous() && val.parent().is_anonymous()
                {
                    // A pattern variable: a local the pattern binds, never assigned.
                    if variables.values.contains_key(val) {
                        return Ok(Err(Stop::Unknown));
                    }
                    let id = self.fresh_id("v");
                    self.names.insert(id.clone(), val.clone());
                    let variable = Expr::fvar(id.clone());
                    variables.types.push((val.clone(), expected.clone()));
                    variables.witness.push(WitnessLocal {
                        name: val.clone(),
                        id,
                        value: variable.clone(),
                        type_: expected.clone(),
                        hole: false,
                    });
                    variables.values.insert(val.clone(), variable.clone());
                    if let Some((actual, expected)) = self.variable_scope(variables)? {
                        return Ok(Err(Stop::Mismatch(actual, expected)));
                    }
                    return Ok(Ok((variable, expected.clone())));
                } else {
                    return Ok(Err(Stop::Unknown));
                }
            }
            _ => return Ok(Err(Stop::Unknown)),
        };
        if let Some(ctor_info) = self.constructor(&constructor)
            && let Some(expected_inst) = self.inst(expected, 0)?
        {
            let expected_red = self.reduce_head(&expected_inst)?;
            let (exp_head, _) = spine(&expected_red);
            if let Some(target_family) = const_name(exp_head)
                && *target_family != ctor_info.induct
                && let Some(target_induct) = self.inductive(target_family)
                && target_induct.num_params == 0
                && target_induct.num_indices == 0
                && target_induct.base.level_params.is_empty()
                && let Some(src_induct) = self.inductive(&ctor_info.induct)
                && src_induct.num_params == 0
                && src_induct.num_indices == 0
                && src_induct.base.level_params.is_empty()
                && self.cx.has_coercion_class("CoeT")?
            {
                let tags = crate::match_pattern::read(&self.cx.txn.env)
                    .map_err(scope::executable::match_pattern_error)?;
                let source_ty = Expr::const_(ctor_info.induct.clone(), Vec::new());
                if let Some(coerced) = self.cx.expand_coercion_pattern_of_type(
                    syntax,
                    &source_ty,
                    &expected_red,
                    target_family,
                    &tags,
                )? {
                    return self.pattern(&coerced, &expected_red, ensure, variables, depth + 1);
                }
            }
        }
        self.application(
            (&constructor, explicit),
            &arguments,
            expected,
            ensure,
            variables,
            depth,
        )
    }

    /// A constructor applied to explicit argument patterns (`elabAppArgs` with the pin's order).
    fn application(
        &mut self,
        head: (&Name, bool),
        arguments: &[&Syntax],
        expected: &Expr,
        ensure: bool,
        variables: &mut Variables,
        depth: usize,
    ) -> Step<(Expr, Expr)> {
        let (constructor, explicit) = head;
        // The pin collects named fields in constructor telescope order, including implicit
        // fields. Reordering source labels must not move a dependent pattern before its index
        // or turn a rigid named index into an inferred wildcard.
        let (base, parameters, definition, arguments) =
            if let Some(info) = self.constructor(constructor) {
                self.cx.require_private_member_access(&info.base.name)?;
                let arguments = patterns::arguments::normalize(self.cx, arguments, &info)?;
                (info.base, info.num_params, false, arguments)
            } else if let Some(info) = self.cx.pattern_definition(constructor)? {
                let arguments = patterns::arguments::normalize_telescope(
                    self.cx,
                    arguments,
                    &info.base.type_,
                    explicit,
                )?;
                (info.base, 0, true, arguments)
            } else {
                return Ok(Err(Stop::Unknown));
            };
        let levels = base
            .level_params
            .iter()
            .cloned()
            .map(Level::param)
            .collect();
        let mut value = Expr::const_(constructor.clone(), levels);
        let mut type_ = base.type_.clone();
        let mut remaining = arguments.into_iter();
        let mut propagated = false;
        let mut binder = 0u32;
        let mut witness_arguments = Vec::new();
        while let ExprNode::ForallE {
            binder_type,
            body,
            binder_info,
            ..
        } = type_.node()
        {
            self.cx.tick()?;
            let (binder_type, body) = (binder_type.clone(), body.clone());
            let syntax = remaining
                .next()
                .ok_or_else(|| failure(SourceInferenceError::Scope))?;
            let parameter_hole = binder < parameters
                && syntax.is_some_and(|syntax| {
                    matches!(syntax.kind(), Some(kind)
                    if kind == &parser_kind(&["Term", "hole"])
                        || kind == &parser_kind(&["Term", "syntheticHole"]))
                });
            let argument = if definition && *binder_info != BinderInfo::Default {
                if let Some(syntax) = syntax.filter(|syntax| !patterns::definitions::hole(syntax)) {
                    match self.inaccessible_pattern_argument(syntax, &binder_type, variables)? {
                        Ok(value) => value,
                        Err(stop) => return Ok(Err(stop)),
                    }
                } else {
                    self.fresh_mvar()
                }
            } else if parameter_hole {
                self.fresh_mvar()
            } else if *binder_info == BinderInfo::Default || syntax.is_some() {
                // An explicit parameter of the family (a promoted index) is an inaccessible
                // position, which FrankenLean's lowering refuses by name; leave it there.
                if binder < parameters {
                    return Ok(Err(Stop::Unknown));
                }
                if !propagated {
                    // `propagateExpectedType`, before the first non-hole explicit argument:
                    // only when the result depends on no remaining argument. Do not mark
                    // `propagated` when skipping a leading hole (`⟨_, ⟨rfl, hn⟩⟩`), so the
                    // next non-hole argument still propagates the expected family/predicate.
                    let hole = syntax.is_none_or(|syntax| {
                        matches!(syntax.kind(), Some(kind)
                        if kind == &parser_kind(&["Term", "hole"])
                            || kind == &parser_kind(&["Term", "syntheticHole"]))
                    });
                    if !hole {
                        propagated = true;
                        if let Some(result) = result_type(&type_)
                            && self.def_eq(&result, expected)? == Answer::Unknown
                        {
                            return Ok(Err(Stop::Unknown));
                        }
                    }
                }
                if let Some(syntax) = syntax {
                    let Some(binder_type) = self.inst(&binder_type, 0)? else {
                        return Ok(Err(Stop::Unknown));
                    };
                    match self.pattern(syntax, &binder_type, true, variables, depth + 1)? {
                        Ok((argument, _)) => argument,
                        // A nested pattern is never refined: its mismatch is the pin's
                        // `Application type mismatch`.
                        Err(stop) => return Ok(Err(stop)),
                    }
                } else {
                    self.fresh_mvar()
                }
            } else {
                self.fresh_mvar()
            };
            if definition {
                let syntax = match syntax {
                    Some(syntax)
                        if *binder_info != BinderInfo::Default
                            && !patterns::definitions::hole(syntax) =>
                    {
                        // An inaccessible term keeps the scope in which it
                        // was read. A later pattern binder with the same user
                        // name must not capture it during the exact witness.
                        let name = self.cx.fresh_name()?;
                        variables.witness.push(WitnessLocal {
                            id: FVarId(name.clone()),
                            name: name.clone(),
                            value: argument.clone(),
                            type_: binder_type.clone(),
                            hole: false,
                        });
                        patterns::identifier(name)
                    }
                    Some(syntax) => self.definition_witness_syntax(syntax)?,
                    None if *binder_info == BinderInfo::Default => patterns::identifier(
                        self.witness_hole(argument.clone(), binder_type.clone(), variables)?,
                    ),
                    None => Syntax::node(
                        parser_kind(&["Term", "hole"]),
                        vec![Syntax::atom(fln_syntax::source::SourceInfo::None, "_")],
                    ),
                };
                witness_arguments.push(syntax);
            }
            type_ = body
                .subst_loose(0, std::slice::from_ref(&argument))
                .map_err(|_| failure(SourceInferenceError::Scope))?;
            value = Expr::app(value, argument);
            binder += 1;
        }
        if remaining.next().is_some() {
            return Ok(Err(Stop::Unknown));
        }
        // A result type alias may expose the discriminant's family. Normalize
        // in a snapshot so no speculative model assignment reaches the caller.
        let normalized_expected;
        let expected = if definition {
            let mut trial = self.cx.clone();
            let result: Result<(Expr, Expr), NatDefinitionElabError> =
                (|| Ok((trial.whnf(&type_)?, trial.whnf(expected)?)))();
            self.cx.txn.budget.heartbeats_consumed = trial.txn.budget.heartbeats_consumed;
            (type_, normalized_expected) = result?;
            &normalized_expected
        } else {
            expected
        };
        let result = match self.def_eq(&type_, expected)? {
            Answer::Yes => Ok((value, type_)),
            // The retry's `elabTermAndSynthesize` does not require the type.
            Answer::No if !ensure => Ok((value, type_)),
            Answer::No => Err(Stop::Mismatch(
                self.render(&type_, 0)?,
                self.render(expected, 0)?,
            )),
            Answer::Unknown => Err(Stop::Unknown),
        };
        if definition && result.is_ok() {
            let head = Syntax::node(
                parser_kind(&["Term", "explicit"]),
                vec![
                    Syntax::atom(fln_syntax::source::SourceInfo::None, "@"),
                    patterns::identifier(
                        Name::from_components(["_root_"]).append_core(constructor),
                    ),
                ],
            );
            let syntax = if witness_arguments.is_empty() {
                head
            } else {
                Syntax::node(
                    parser_kind(&["Term", "app"]),
                    vec![
                        head,
                        Syntax::node(Name::from_components(["null"]), witness_arguments),
                    ],
                )
            };
            self.definition_obligations.push((syntax, expected.clone()));
        }
        Ok(result)
    }

    fn witness_hole(
        &mut self,
        value: Expr,
        type_: Expr,
        variables: &mut Variables,
    ) -> Result<Name, NatDefinitionElabError> {
        let name = self.cx.fresh_name()?;
        variables.witness.push(WitnessLocal {
            name: name.clone(),
            id: FVarId(name.clone()),
            value,
            type_,
            hole: true,
        });
        Ok(name)
    }

    fn definition_witness_syntax(
        &mut self,
        syntax: &Syntax,
    ) -> Result<Syntax, NatDefinitionElabError> {
        enum Task<'a> {
            Visit(&'a Syntax),
            Build(fln_syntax::source::SourceInfo, Name, usize),
        }
        let mut pending = vec![Task::Visit(syntax)];
        let mut values = Vec::new();
        while let Some(task) = pending.pop() {
            self.cx.tick()?;
            match task {
                Task::Visit(syntax) => {
                    if let Some(name) = self.source_holes.get(&syntax_address(syntax)) {
                        values.push(patterns::identifier(name.clone()));
                    } else if let Some((name, _, _)) = patterns::named::parts(syntax)? {
                        values.push(patterns::identifier(name));
                    } else if let Syntax::Node { info, kind, args } = syntax {
                        pending.push(Task::Build(*info, kind.clone(), values.len()));
                        pending.extend(args.iter().rev().map(Task::Visit));
                    } else {
                        values.push(syntax.clone());
                    }
                }
                Task::Build(info, kind, start) => {
                    let args = values.split_off(start);
                    values.push(Syntax::Node { info, kind, args });
                }
            }
        }
        values
            .pop()
            .ok_or_else(|| failure(SourceInferenceError::Scope))
    }

    fn check_definition_obligations(
        &mut self,
        variables: &Variables,
    ) -> Result<(), NatDefinitionElabError> {
        if self.definition_obligations.is_empty() {
            return Ok(());
        }
        let unsupported = || {
            patterns::definitions::unsupported(
                "the original definition pattern has an unresolved typing witness",
            )
        };
        // Keep solved holes as their solved values. Only genuinely unassigned
        // source holes become fresh rigid locals, in the original binder order.
        for local in &variables.witness {
            if local.hole
                && let ExprNode::MVar { id } = local.value.node()
                && !self.assigned.contains_key(&id.0)
            {
                self.assigned
                    .insert(id.0.clone(), Expr::fvar(local.id.clone()));
            }
        }
        let mut locals = Vec::new();
        for local in &variables.witness {
            self.cx.tick()?;
            let type_ = self.inst(&local.type_, 0)?.ok_or_else(unsupported)?;
            let value = self.inst(&local.value, 0)?.ok_or_else(unsupported)?;
            if type_.has_expr_mvar() || value.has_expr_mvar() {
                return Err(unsupported());
            }
            locals.push((local, type_, value));
        }
        let obligations = std::mem::take(&mut self.definition_obligations);
        for (syntax, expected) in obligations {
            let expected = self.inst(&expected, 0)?.ok_or_else(unsupported)?;
            if expected.has_expr_mvar() {
                return Err(unsupported());
            }
            let mut trial = self.cx.clone();
            let result: Result<(), NatDefinitionElabError> = (|| {
                let mut pending: Vec<_> = locals
                    .iter()
                    .map(|(local, type_, value)| (*local, type_.clone(), value.clone()))
                    .collect();
                while !pending.is_empty() {
                    trial.tick()?;
                    let mut deferred = Vec::new();
                    let mut progressed = false;
                    for (local, type_, value) in pending {
                        trial.tick()?;
                        let type_ready = !trial
                            .elimination_reads(&type_)?
                            .iter()
                            .any(|id| !trial.txn.lctx.contains(id));
                        let is_param = value == Expr::fvar(local.id.clone());
                        let value_ready = is_param
                            || !trial
                                .elimination_reads(&value)?
                                .iter()
                                .any(|id| !trial.txn.lctx.contains(id));
                        if !type_ready || !value_ready {
                            deferred.push((local, type_, value));
                            continue;
                        }
                        if is_param {
                            trial.txn.lctx.add_param(
                                local.id.clone(),
                                local.name.clone(),
                                type_,
                                BinderInfo::Default,
                            );
                        } else {
                            trial.txn.lctx.add_let(
                                local.id.clone(),
                                local.name.clone(),
                                type_,
                                value,
                            );
                        }
                        progressed = true;
                    }
                    if !progressed {
                        return Err(unsupported());
                    }
                    pending = deferred;
                }
                if trial
                    .elimination_reads(&expected)?
                    .iter()
                    .any(|id| !trial.txn.lctx.contains(id))
                {
                    return Err(unsupported());
                }
                // This is the original alias applied to the original typed
                // arguments. Both ordinary unification (including universes)
                // and the kernel check the actual expected type.
                let term = trial.term(&syntax, Some(expected.clone()))?;
                let term = trial.finish_term(term, Some(&expected))?;
                let value = trial.instantiate(&term.value)?;
                let expected = trial.instantiate(&expected)?;
                trial.check_definition_pattern_term(value, expected)
            })();
            self.cx.txn.budget.heartbeats_consumed = trial.txn.budget.heartbeats_consumed;
            result?;
        }
        Ok(())
    }

    /// An implicit definition argument is a term in the current scope, never a
    /// new pattern binder. Existing earlier pattern variables are model locals;
    /// simple constants are read without running a term provider. The exact
    /// ordinary-term/kernel witness below is the authority for their typing.
    fn inaccessible_pattern_argument(
        &mut self,
        syntax: &Syntax,
        expected: &Expr,
        variables: &Variables,
    ) -> Step<Expr> {
        let mut syntax = syntax;
        while let Some(inner) = parenthesized_inner(syntax)? {
            syntax = inner;
        }
        let typed = if let Syntax::Ident { val, .. } = syntax
            && let Some(value) = variables.values.get(val)
            && let Some((_, type_)) = variables.types.iter().find(|(name, _)| name == val)
        {
            Typed {
                value: value.clone(),
                type_: type_.clone(),
            }
        } else if let Syntax::Ident { val, .. } = syntax {
            if let Some(local) = self.cx.txn.lctx.find_by_user_name(val) {
                Typed {
                    value: Expr::fvar(local.id.clone()),
                    type_: local.type_.clone(),
                }
            } else {
                let (name, _) = self.cx.resolve_unambiguous_identifier_name(syntax)?;
                let Some(info) = name.and_then(|name| self.cx.txn.env.find(&name)).cloned() else {
                    return Ok(Err(Stop::Unknown));
                };
                let base = info.constant_val();
                Typed {
                    value: Expr::const_(
                        base.name.clone(),
                        base.level_params
                            .iter()
                            .cloned()
                            .map(Level::param)
                            .collect(),
                    ),
                    type_: base.type_.clone(),
                }
            }
        } else {
            match self.app_argument(syntax)? {
                Argument::Numeral(value) => Typed {
                    value: nat_literal(value),
                    type_: nat_const(),
                },
                Argument::Typed(value, type_) => Typed { value, type_ },
                _ => return Ok(Err(Stop::Unknown)),
            }
        };
        match self.def_eq(&typed.type_, expected)? {
            Answer::Yes => Ok(Ok(typed.value)),
            Answer::No => Ok(Err(Stop::Mismatch(
                self.render(&typed.type_, 0)?,
                self.render(expected, 0)?,
            ))),
            Answer::Unknown => Ok(Err(Stop::Unknown)),
        }
    }

    /// The pin's `elabAppArgs` over an application written as `c a₁ … aₙ` against `expected`,
    /// as far as R1 needs it (`check_application_typing`). `None` where the pin's verdict is
    /// not decided here.
    fn application_verdict(
        &mut self,
        syntax: &Syntax,
        expected: &Expr,
    ) -> Result<Option<(String, String)>, NatDefinitionElabError> {
        let mut syntax = syntax;
        while let Some(inner) = parenthesized_inner(syntax)? {
            syntax = inner;
        }
        let Syntax::Node { kind, args, .. } = syntax else {
            return Ok(None);
        };
        if kind != &parser_kind(&["Term", "app"]) {
            return Ok(None);
        }
        let [
            head @ Syntax::Ident { val, .. },
            Syntax::Node {
                args: arguments, ..
            },
        ] = args.as_slice()
        else {
            return Ok(None);
        };
        if self.cx.txn.lctx.find_by_user_name(val).is_some() {
            return Ok(None);
        }
        // An ambiguous or unknown head is the elaborator's to report, in the pin's words.
        let (Some(name), _) = self.cx.resolve_unambiguous_identifier_name(head)? else {
            return Ok(None);
        };
        let Some(constant) = self.cx.txn.env.find(&name).cloned() else {
            return Ok(None);
        };
        let expected = self.cx.instantiate(expected)?;
        if expected.has_expr_mvar() || expected.has_loose_bvars() {
            return Ok(None);
        }
        let mut type_ = constant.constant_val().type_.clone();
        let mut remaining = arguments.iter();
        let mut propagated = false;
        let mut uncertain = false;
        // The metavariables implicit binders introduced: the measured stuck heads (`{P}`).
        let mut implicit = HashSet::new();
        while let ExprNode::ForallE {
            binder_type,
            body,
            binder_info,
            ..
        } = type_.node()
        {
            self.cx.tick()?;
            let (binder_type, body) = (binder_type.clone(), body.clone());
            let value = if *binder_info == BinderInfo::Default {
                let Some(syntax) = remaining.next() else {
                    return Ok(None);
                };
                let argument = self.app_argument(syntax)?;
                if !propagated {
                    propagated = true;
                    if !matches!(argument, Argument::Hole)
                        && let Some(result) = result_type(&type_)
                        && self.def_eq(&result, &expected)? == Answer::Unknown
                    {
                        return Ok(None);
                    }
                }
                let Some(binder) = self.inst(&binder_type, 0)? else {
                    return Ok(None);
                };
                let binder = beta(binder, 0)?;
                let stuck = {
                    let (head, args) = spine(&binder);
                    !args.is_empty()
                        && self
                            .model_mvar(head)
                            .is_some_and(|name| implicit.contains(&name))
                };
                match argument {
                    Argument::Hole => self.fresh_mvar(),
                    Argument::Numeral(value) => {
                        if self.model_mvar(&binder).is_some() || const_name(&binder) == Some(&nat())
                        {
                            nat_literal(value)
                        } else {
                            return Ok(None);
                        }
                    }
                    Argument::Typed(value, argument_type) => {
                        if stuck {
                            // `ensureArgType` fails on the stuck equation and the coercion is
                            // postponed. An earlier argument the model did not follow could have
                            // assigned the head, so the placeholder is only certain before one.
                            if uncertain || !self.rigid_term(&argument_type) {
                                return Ok(None);
                            }
                            self.fresh_placeholder()
                        } else if self.def_eq(&argument_type, &binder)? == Answer::Yes {
                            value
                        } else {
                            return Ok(None);
                        }
                    }
                    Argument::Other => {
                        uncertain = true;
                        self.fresh_mvar()
                    }
                }
            } else {
                let hole = self.fresh_mvar();
                if let Some(name) = self.model_mvar(&hole) {
                    implicit.insert(name);
                }
                hole
            };
            type_ = body
                .subst_loose(0, std::slice::from_ref(&value))
                .map_err(|_| failure(SourceInferenceError::Scope))?;
        }
        if remaining.next().is_some() {
            return Ok(None);
        }
        // The application meets its expected type before any postponed argument is resolved.
        if self.pinned(&type_, &expected, 0)? {
            return Ok(Some((self.render(&type_, 0)?, self.render(&expected, 0)?)));
        }
        if !uncertain && self.def_eq(&type_, &expected)? == Answer::No {
            let (Some(result), Some(wanted)) = (self.inst(&type_, 0)?, self.inst(&expected, 0)?)
            else {
                return Ok(None);
            };
            let (result, wanted) = (beta(result, 0)?, beta(wanted, 0)?);
            // Only the measured stuck result is refused here (`?P 3` for an implicit `{P}` against
            // a rigid type); any other `No` is left alone. An argument that is a local makes the
            // equation a pattern the pin may solve (`False.rec _ h : ?motive h`).
            let (head, args) = spine(&result);
            let implicit_head = self
                .model_mvar(head)
                .is_some_and(|name| implicit.contains(&name));
            let pattern = args
                .iter()
                .any(|arg| matches!(arg.node(), ExprNode::FVar { .. }));
            if implicit_head
                && !pattern
                && self.stuck_against(&result, &wanted) == Some(Answer::No)
                && !self.first_order_approximable(&result, &wanted)?
            {
                return Ok(Some((self.render(&result, 0)?, self.render(&wanted, 0)?)));
            }
        }
        Ok(None)
    }

    /// An explicit argument's syntax, read as far as R1 needs.
    fn app_argument(&mut self, syntax: &Syntax) -> Result<Argument, NatDefinitionElabError> {
        let mut syntax = syntax;
        while let Some(inner) = parenthesized_inner(syntax)? {
            syntax = inner;
        }
        let hole = parser_kind(&["Term", "hole"]);
        let synthetic = parser_kind(&["Term", "syntheticHole"]);
        if matches!(syntax.kind(), Some(kind) if kind == &hole || kind == &synthetic) {
            return Ok(Argument::Hole);
        }
        if syntax.kind() == Some(&Name::from_components(["num"])) {
            if let Syntax::Node { args, .. } = syntax
                && let [Syntax::Atom { val, .. }] = args.as_slice()
                && let Ok(Literal::Nat(value)) = decode_natural(val)
                && let Some(value) = value.to_u64()
            {
                return Ok(Argument::Numeral(value));
            }
            return Ok(Argument::Other);
        }
        // `(e : T)` with `T` a parameterless inductive type (`Nat`, `Bool`): its type is known
        // and rigid; its value is left to the elaborator.
        if syntax.kind() == Some(&parser_kind(&["Term", "typeAscription"])) {
            if let Syntax::Node { args, .. } = syntax
                && args.len() == 5
                && let Syntax::Node {
                    args: annotation, ..
                } = &args[3]
                && let [head @ Syntax::Ident { val, .. }] = annotation.as_slice()
                && self.cx.txn.lctx.find_by_user_name(val).is_none()
                && let (Some(name), _) = self.cx.resolve_unambiguous_identifier_name(head)?
                && let Some(info) = self.inductive(&name)
                && info.num_params == 0
                && info.num_indices == 0
                && info.base.level_params.is_empty()
            {
                let value = self.fresh_mvar();
                return Ok(Argument::Typed(value, Expr::const_(name, vec![])));
            }
            return Ok(Argument::Other);
        }
        let Syntax::Ident {
            val, preresolved, ..
        } = syntax
        else {
            return Ok(Argument::Other);
        };
        if let Some(decl) = self.cx.txn.lctx.find_by_user_name(val).cloned() {
            let type_ = self.cx.instantiate(&decl.type_)?;
            if decl.value.is_some() || type_.has_expr_mvar() {
                return Ok(Argument::Other);
            }
            return Ok(Argument::Typed(Expr::fvar(decl.id), type_));
        }
        // Macro quotations preserve definition-site resolution and hygiene.
        // Their Boolean constants are the same rigid values as source `true`
        // and `false`; spelling alone must not select a use-site namesake.
        let bool_ = Name::from_components(["Bool"]);
        let bool_values = [
            Name::str(bool_.clone(), "true"),
            Name::str(bool_.clone(), "false"),
        ];
        let unscoped = val.erase_macro_scopes();
        let bare = ["true", "false"]
            .into_iter()
            .find(|label| unscoped == Name::from_components([*label]));
        let exact = preresolved.iter().any(|target| {
            matches!(target, fln_syntax::tree::Preresolved::Decl { name, .. }
                if bool_values.contains(name))
        });
        let rooted = bool_values
            .iter()
            .any(|value| unscoped == Name::from_components(["_root_"]).append_core(value));
        if bare.is_none() && !bool_values.contains(&unscoped) && !rooted && !exact {
            return Ok(Argument::Other);
        }
        let (resolved, explicit_target) = self.cx.resolve_unambiguous_identifier_name(syntax)?;
        let resolved = resolved.or_else(|| {
            (!explicit_target)
                .then(|| bare.map(|label| Name::str(bool_.clone(), label)))
                .flatten()
        });
        if let Some(resolved) = resolved
            && bool_values.contains(&resolved)
        {
            return Ok(Argument::Typed(
                Expr::const_(resolved, vec![]),
                Expr::const_(bool_, vec![]),
            ));
        }
        Ok(Argument::Other)
    }

    /// Whether the result type puts a postponed argument's placeholder against a rigid term of
    /// the expected type, walking both through the same rigid heads.
    fn pinned(
        &mut self,
        result: &Expr,
        expected: &Expr,
        depth: usize,
    ) -> Result<bool, NatDefinitionElabError> {
        self.cx.tick()?;
        if depth > DEPTH {
            return Ok(false);
        }
        let (Some(result), Some(expected)) = (self.inst(result, 0)?, self.inst(expected, 0)?)
        else {
            return Ok(false);
        };
        let (result, expected) = (beta(result, 0)?, beta(expected, 0)?);
        if self.placeholder(&result) {
            return Ok(self.rigid_term(&expected));
        }
        let (result_head, result_args) = spine(&result);
        let (expected_head, expected_args) = spine(&expected);
        let (Some(name), Some(other)) = (const_name(result_head), const_name(expected_head)) else {
            return Ok(false);
        };
        if name != other || !self.rigid_head(name) || result_args.len() != expected_args.len() {
            return Ok(false);
        }
        let pairs: Vec<(Expr, Expr)> = result_args
            .into_iter()
            .cloned()
            .zip(expected_args.into_iter().cloned())
            .collect();
        for (left, right) in pairs {
            if self.pinned(&left, &right, depth + 1)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// `eraseIndices`: the family's indices replaced by fresh metavariables, its parameters
    /// erased in turn. A type that is not an inductive family application is kept.
    fn erase_indices(
        &mut self,
        type_: &Expr,
        depth: usize,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        self.cx.tick()?;
        if depth > DEPTH {
            return Ok(None);
        }
        let reduced = self.reduce_head_default(type_)?;
        let (head, args) = spine(&reduced);
        let Some(info) = const_name(head).and_then(|name| self.inductive(name)) else {
            return Ok(Some(type_.clone()));
        };
        let params = info.num_params as usize;
        if args.len() != params + info.num_indices as usize {
            return Ok(None);
        }
        let mut erased = head.clone();
        for (position, arg) in args.into_iter().enumerate() {
            let arg = if position < params {
                match self.erase_indices(arg, depth + 1)? {
                    Some(arg) => arg,
                    None => return Ok(None),
                }
            } else {
                self.fresh_mvar()
            };
            erased = Expr::app(erased, arg);
        }
        Ok(Some(erased))
    }

    /// `findDiscrRefinementPath`'s `goType`: the pattern's type against the expected one.
    fn type_path(
        &mut self,
        pattern: &Expr,
        expected: &Expr,
        depth: usize,
    ) -> Result<Path, NatDefinitionElabError> {
        self.cx.tick()?;
        if depth > DEPTH {
            return Ok(Path::Unknown);
        }
        let (Some(pattern), Some(expected)) = (self.inst(pattern, 0)?, self.inst(expected, 0)?)
        else {
            return Ok(Path::Unknown);
        };
        let pattern = self.reduce_head(&pattern)?;
        let expected = self.reduce_head(&expected)?;
        let (pattern_head, pattern_args) = spine(&pattern);
        let (expected_head, expected_args) = spine(&expected);
        let (Some(name), Some(other)) = (const_name(pattern_head), const_name(expected_head))
        else {
            return Ok(Path::Unknown);
        };
        let Some(info) = self.inductive(name) else {
            return Ok(Path::Unknown);
        };
        if expected_args.is_empty() || name != other || pattern_args.len() != expected_args.len() {
            return Ok(Path::None);
        }
        let params = info.num_params as usize;
        let pairs: Vec<(Expr, Expr)> = pattern_args
            .into_iter()
            .cloned()
            .zip(expected_args.into_iter().cloned())
            .collect();
        for (position, (left, right)) in pairs.into_iter().enumerate() {
            match self.def_eq(&left, &right)? {
                Answer::Yes => continue,
                Answer::Unknown => return Ok(Path::Unknown),
                Answer::No => {}
            }
            let rest = if position < params {
                self.type_path(&left, &right, depth + 1)?
            } else {
                self.index_path(&left, &right, depth + 1)?
            };
            return Ok(match rest {
                Path::Found(mut path) => {
                    path.insert(0, position);
                    Path::Found(path)
                }
                other => other,
            });
        }
        Ok(Path::None)
    }

    /// `findDiscrRefinementPath`'s `goIndex`, on the pin's `whnfD` shapes.
    fn index_path(
        &mut self,
        pattern: &Expr,
        expected: &Expr,
        depth: usize,
    ) -> Result<Path, NatDefinitionElabError> {
        self.cx.tick()?;
        if depth > DEPTH {
            return Ok(Path::Unknown);
        }
        let left = self.shape(pattern)?;
        let right = self.shape(expected)?;
        if matches!(left, Some(Shape::Var)) || matches!(right, Some(Shape::Var)) {
            return Ok(Path::Found(Vec::new()));
        }
        let (Some(left), Some(right)) = (left, right) else {
            return Ok(Path::Unknown);
        };
        let (name, left_args, right_args) = match (left, right) {
            (Shape::Constructor(left, left_args), Shape::Constructor(right, right_args))
                if left == right
                    && left_args.len() == right_args.len()
                    && !right_args.is_empty() =>
            {
                (left, left_args, right_args)
            }
            _ => return Ok(Path::None),
        };
        let Some(info) = self.constructor(&name) else {
            return Ok(Path::None);
        };
        let params = info.num_params as usize;
        for (position, (left, right)) in left_args.iter().zip(&right_args).enumerate() {
            match self.def_eq(left, right)? {
                Answer::Yes => continue,
                Answer::Unknown => return Ok(Path::Unknown),
                Answer::No if position < params => return Ok(Path::None),
                Answer::No => {}
            }
            return Ok(match self.index_path(left, right, depth + 1)? {
                Path::Found(mut path) => {
                    path.insert(0, position);
                    Path::Found(path)
                }
                other => other,
            });
        }
        Ok(Path::None)
    }

    /// The pin's `whnfD` of an index term, as far as the refinement reads it: closed Nat
    /// arithmetic is a literal, `e + k` is `Nat.succ (e + (k - 1))`, `e + 0` is `e`. Aliases
    /// and local definitions reduce at default transparency; an opaque head remains unknown.
    fn shape(&mut self, expr: &Expr) -> Result<Option<Shape>, NatDefinitionElabError> {
        let Some(expr) = self.inst(expr, 0)? else {
            return Ok(None);
        };
        let expr = self.reduce_head_default(&expr)?;
        if self.model_mvar(&expr).is_some() {
            return Ok(Some(Shape::Atomic));
        }
        if let Some((base, offset)) = nat_view(&expr, 0) {
            if base.is_some() && self.closed_nat(&expr)?.is_some() {
                return Ok(Some(Shape::Atomic));
            }
            return Ok(match base {
                None => Some(Shape::Atomic),
                Some(base) if offset == 0 => return self.shape(&base),
                Some(base) => {
                    // `Nat.succ e` is itself; `e + k` unfolds through `Nat.add` one step.
                    let (head, args) = spine(&expr);
                    let argument = if is_const(head, &["Nat", "succ"]) {
                        args[0].clone()
                    } else {
                        with_offset_add(base, offset - 1)
                    };
                    Some(Shape::Constructor(
                        Name::from_components(["Nat", "succ"]),
                        vec![argument],
                    ))
                }
            });
        }
        match expr.node() {
            ExprNode::FVar { id } => return Ok(self.rigid(id).then_some(Shape::Var)),
            ExprNode::Lit { .. } => return Ok(Some(Shape::Atomic)),
            _ => {}
        }
        let (head, args) = spine(&expr);
        Ok(match const_name(head) {
            Some(name) if self.constructor(name).is_some() => Some(if args.is_empty() {
                Shape::Atomic
            } else {
                Shape::Constructor(name.clone(), args.into_iter().cloned().collect())
            }),
            _ => None,
        })
    }

    /// `getIndexToInclude?`: the subterm at `path` of the discriminant's type, each step after
    /// `whnfD`. `Ok(None)` when the path leaves an application (the pin then keeps its error).
    fn index_to_include(
        &mut self,
        type_: &Expr,
        path: &[usize],
    ) -> Result<Result<Option<Expr>, Stop>, NatDefinitionElabError> {
        let mut current = type_.clone();
        for (step, position) in path.iter().enumerate() {
            self.cx.tick()?;
            current = self.reduce_head_default(&current)?;
            let (head, head_args) = spine(&current);
            let args: Vec<Expr> =
                if const_name(head).is_some_and(|name| self.inductive(name).is_some()) {
                    head_args.into_iter().cloned().collect()
                } else if step == 0 {
                    return Ok(Err(Stop::Unknown));
                } else {
                    match self.shape(&current)? {
                        Some(Shape::Constructor(_, args)) => args,
                        Some(Shape::Var | Shape::Atomic) => return Ok(Ok(None)),
                        None => return Ok(Err(Stop::Unknown)),
                    }
                };
            let Some(next) = args.get(*position) else {
                return Ok(Ok(None));
            };
            current = next.clone();
        }
        Ok(Ok(Some(current)))
    }

    /// Whether a local in the discriminants' types depends on `index` without being one of
    /// them (`collectDeps` would add it).
    fn has_dependents(
        &mut self,
        index: &FVarId,
        discrs: &[Discriminant],
    ) -> Result<bool, NatDefinitionElabError> {
        let mut seen = Vec::new();
        for discr in discrs {
            collect_fvars(&discr.type_, &mut seen, 0);
        }
        for id in seen {
            self.cx.tick()?;
            if &id == index
                || discrs
                    .iter()
                    .any(|discr| matches!(discr.value.node(), ExprNode::FVar { id: value } if value == &id))
            {
                continue;
            }
            if let Some(decl) = self.cx.txn.lctx.find(&id)
                && (decl.type_.has_fvar() && mentions_fvar(&decl.type_, index, 0)
                    || decl
                        .value
                        .as_ref()
                        .is_some_and(|value| mentions_fvar(value, index, 0)))
            {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// `kabstract` of a non-local index: subterms with its head and arity that are
    /// definitionally equal to it become the placeholder. `None` when an answer is unknown.
    fn abstract_term(
        &mut self,
        expr: &Expr,
        index: &Expr,
        placeholder: &FVarId,
        depth: usize,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        self.cx.tick()?;
        if depth > DEPTH {
            return Ok(None);
        }
        let (index_head, index_args) = spine(index);
        let (head, args) = spine(expr);
        let heads_match = match (head.node(), index_head.node()) {
            (ExprNode::Const { name: a, .. }, ExprNode::Const { name: b, .. }) => a == b,
            (
                ExprNode::Proj {
                    struct_name: s1,
                    idx: i1,
                    ..
                },
                ExprNode::Proj {
                    struct_name: s2,
                    idx: i2,
                    ..
                },
            ) => s1 == s2 && i1 == i2,
            _ => false,
        };
        if heads_match && args.len() == index_args.len() {
            match self.def_eq(expr, index)? {
                Answer::Yes => return Ok(Some(Expr::fvar(placeholder.clone()))),
                Answer::Unknown => return Ok(None),
                Answer::No => {}
            }
        }
        Ok(Some(match expr.node() {
            ExprNode::App { f, a } => {
                let (Some(f), Some(a)) = (
                    self.abstract_term(f, index, placeholder, depth + 1)?,
                    self.abstract_term(a, index, placeholder, depth + 1)?,
                ) else {
                    return Ok(None);
                };
                Expr::app(f, a)
            }
            ExprNode::MData { data, expr } => {
                let Some(expr) = self.abstract_term(expr, index, placeholder, depth + 1)? else {
                    return Ok(None);
                };
                Expr::mdata(data.clone(), expr)
            }
            ExprNode::Proj {
                struct_name,
                idx,
                expr,
            } => {
                let Some(expr) = self.abstract_term(expr, index, placeholder, depth + 1)? else {
                    return Ok(None);
                };
                Expr::proj(struct_name.clone(), *idx, expr)
            }
            ExprNode::FVar { .. }
            | ExprNode::Const { .. }
            | ExprNode::Lit { .. }
            | ExprNode::Sort { .. } => expr.clone(),
            _ => return Ok(None),
        }))
    }

    /// The pin-style rendering of a type, for the message.
    fn render(&mut self, expr: &Expr, depth: usize) -> Result<String, NatDefinitionElabError> {
        self.cx.tick()?;
        if depth > 8 {
            return Ok("…".to_owned());
        }
        let Some(expr) = self.inst(expr, 0)? else {
            return Ok("…".to_owned());
        };
        if let Some((base, offset)) = nat_view(&expr, 0) {
            return Ok(match base {
                None => offset.to_string(),
                Some(base) if offset == 0 => self.render(&base, depth + 1)?,
                Some(base) => format!("{} + {offset}", self.render(&base, depth + 1)?),
            });
        }
        Ok(match expr.node() {
            ExprNode::FVar { id } => self
                .names
                .get(id)
                .cloned()
                .or_else(|| self.cx.txn.lctx.find(id).map(|decl| decl.user_name.clone()))
                .map_or_else(|| "_".to_owned(), |name| name.to_display_string()),
            ExprNode::MVar { .. } => "?_".to_owned(),
            ExprNode::Const { name, .. } => name.to_display_string(),
            ExprNode::App { .. } => {
                let (head, args) = spine(&expr);
                let mut text = self.render(head, depth + 1)?;
                for arg in args {
                    let arg_text = self.render(arg, depth + 1)?;
                    if arg_text.contains(' ') {
                        text.push_str(&format!(" ({arg_text})"));
                    } else {
                        text.push(' ');
                        text.push_str(&arg_text);
                    }
                }
                text
            }
            _ => "…".to_owned(),
        })
    }
}

enum Round {
    /// Every alternative elaborated.
    Accepted,
    /// The pin's error stands: the match is refused.
    Refused((String, String)),
    /// A top-level pattern's mismatch has a refinement path.
    Refine {
        pattern: usize,
        path: Vec<usize>,
        mismatch: (String, String),
    },
    Unknown,
}

/// `e + k` written as `Nat.add e k` (`e` itself when `k` is zero), the shape `whnfD` leaves.
fn with_offset_add(base: Expr, offset: u64) -> Expr {
    Expr::app(
        Expr::app(
            Expr::const_(Name::from_components(["Nat", "add"]), vec![]),
            base,
        ),
        nat_literal(offset),
    )
}

/// The result type once every remaining binder is passed, if it depends on none of them.
fn result_type(type_: &Expr) -> Option<Expr> {
    let mut type_ = type_;
    while let ExprNode::ForallE { body, .. } = type_.node() {
        type_ = body;
    }
    // The type has been instantiated up to here, so a loose variable is a remaining binder.
    (!type_.has_loose_bvars()).then(|| type_.clone())
}

/// Whether the model metavariable `id` occurs in `expr`; `None` past the depth bound.
fn occurs(id: &Name, expr: &Expr, depth: usize) -> Option<bool> {
    if depth > DEPTH {
        return None;
    }
    if !expr.has_expr_mvar() {
        return Some(false);
    }
    match expr.node() {
        ExprNode::MVar { id: other } => Some(&other.0 == id),
        ExprNode::App { f, a } => Some(occurs(id, f, depth + 1)? || occurs(id, a, depth + 1)?),
        ExprNode::Lam {
            binder_type, body, ..
        }
        | ExprNode::ForallE {
            binder_type, body, ..
        } => Some(occurs(id, binder_type, depth + 1)? || occurs(id, body, depth + 1)?),
        ExprNode::LetE {
            type_, value, body, ..
        } => Some(
            occurs(id, type_, depth + 1)?
                || occurs(id, value, depth + 1)?
                || occurs(id, body, depth + 1)?,
        ),
        ExprNode::MData { expr, .. } | ExprNode::Proj { expr, .. } => occurs(id, expr, depth + 1),
        _ => None,
    }
}

fn mentions_fvar(expr: &Expr, id: &FVarId, depth: usize) -> bool {
    if depth > DEPTH {
        return true;
    }
    if !expr.has_fvar() {
        return false;
    }
    match expr.node() {
        ExprNode::FVar { id: other } => other == id,
        ExprNode::App { f, a } => {
            mentions_fvar(f, id, depth + 1) || mentions_fvar(a, id, depth + 1)
        }
        ExprNode::Lam {
            binder_type, body, ..
        }
        | ExprNode::ForallE {
            binder_type, body, ..
        } => mentions_fvar(binder_type, id, depth + 1) || mentions_fvar(body, id, depth + 1),
        ExprNode::LetE {
            type_, value, body, ..
        } => {
            mentions_fvar(type_, id, depth + 1)
                || mentions_fvar(value, id, depth + 1)
                || mentions_fvar(body, id, depth + 1)
        }
        ExprNode::MData { expr, .. } | ExprNode::Proj { expr, .. } => {
            mentions_fvar(expr, id, depth + 1)
        }
        _ => false,
    }
}

fn collect_fvars(expr: &Expr, seen: &mut Vec<FVarId>, depth: usize) {
    if depth > DEPTH || !expr.has_fvar() {
        return;
    }
    match expr.node() {
        ExprNode::FVar { id } => {
            if !seen.contains(id) {
                seen.push(id.clone());
            }
        }
        ExprNode::App { f, a } => {
            collect_fvars(f, seen, depth + 1);
            collect_fvars(a, seen, depth + 1);
        }
        ExprNode::Lam {
            binder_type, body, ..
        }
        | ExprNode::ForallE {
            binder_type, body, ..
        } => {
            collect_fvars(binder_type, seen, depth + 1);
            collect_fvars(body, seen, depth + 1);
        }
        ExprNode::LetE {
            type_, value, body, ..
        } => {
            collect_fvars(type_, seen, depth + 1);
            collect_fvars(value, seen, depth + 1);
            collect_fvars(body, seen, depth + 1);
        }
        ExprNode::MData { expr, .. } | ExprNode::Proj { expr, .. } => {
            collect_fvars(expr, seen, depth + 1);
        }
        _ => {}
    }
}

/// Whether `expr` holds a subterm with `term`'s head constant and arity (`kabstract`'s key).
fn mentions_head(expr: &Expr, term: &Expr) -> bool {
    let (head, args) = spine(term);
    let Some(name) = const_name(head) else {
        return true;
    };
    let arity = args.len();
    let mut pending = vec![expr];
    while let Some(next) = pending.pop() {
        let (inner_head, inner_args) = spine(next);
        if const_name(inner_head) == Some(name) && inner_args.len() == arity {
            return true;
        }
        match next.node() {
            ExprNode::App { f, a } => {
                pending.push(f);
                pending.push(a);
            }
            ExprNode::Lam {
                binder_type, body, ..
            }
            | ExprNode::ForallE {
                binder_type, body, ..
            } => {
                pending.push(binder_type);
                pending.push(body);
            }
            ExprNode::LetE {
                type_, value, body, ..
            } => {
                pending.push(type_);
                pending.push(value);
                pending.push(body);
            }
            ExprNode::MData { expr, .. } | ExprNode::Proj { expr, .. } => pending.push(expr),
            _ => {}
        }
    }
    false
}

fn has_model_fvar(expr: &Expr) -> bool {
    let mut seen = Vec::new();
    collect_fvars(expr, &mut seen, 0);
    let root = Name::from_components(["_fln_pin_pattern"]);
    seen.iter().any(|id| id.0.parent().parent() == root)
}

fn has_model_placeholder(expr: &Expr) -> bool {
    let mut seen = Vec::new();
    collect_fvars(expr, &mut seen, 0);
    let placeholder_root = Name::from_components(["_fln_pin_pattern", "d"]);
    seen.iter().any(|id| id.0.parent() == placeholder_root)
}

fn replace_fvar(expr: &Expr, id: &FVarId, value: &Expr) -> Result<Expr, NatDefinitionElabError> {
    expr.abstract_fvar(id, 0)
        .and_then(|abstracted| abstracted.subst_loose(0, std::slice::from_ref(value)))
        .map_err(|_| failure(SourceInferenceError::Scope))
}

#[cfg(test)]
mod reduction_tests {
    use super::*;

    fn model(context: &mut Context) -> Model<'_> {
        Model {
            cx: context,
            assigned: HashMap::new(),
            next: 0,
            names: HashMap::new(),
            placeholders: HashSet::new(),
            applications: false,
            definition_obligations: Vec::new(),
            source_holes: HashMap::new(),
            verify_definitions: false,
        }
    }

    fn unchanged(context: &Context, before: &ElabTxn) {
        assert_eq!(context.txn.env, before.env);
        assert_eq!(context.txn.lctx, before.lctx);
        assert_eq!(context.txn.mvars, before.mvars);
        assert_eq!(context.txn.universes, before.universes);
        assert_eq!(context.txn.constraints, before.constraints);
        assert_eq!(context.bound_metavars.len(), 1);
    }

    #[test]
    fn reduction_charges_success_and_refusal_without_publishing_pending_assignments() {
        let environment = crate::seed::bootstrap_nat_environment(Budget::DEFAULT).unwrap();
        let mut context = Context::new(&environment, Budget::DEFAULT);
        let outer = context.txn.lctx.clone();
        let local = FVarId(Name::from_components(["n"]));
        context.txn.lctx.add_param(
            local.clone(),
            local.0.clone(),
            nat_const(),
            BinderInfo::Default,
        );
        let goal = MVarId(Name::from_components(["captured"]));
        context.txn.mvars.declare(
            goal.clone(),
            goal.0.clone(),
            nat_const(),
            context.txn.lctx.clone(),
            MetavarKind::SyntheticOpaque,
            0,
            None,
        );
        context.instance_goals.push(goal.clone());
        let mut body = Typed {
            value: Expr::mvar(goal.clone()),
            type_: nat_const(),
        };
        let captured = context.txn.lctx.find(&local).unwrap().clone();
        context
            .capture_bound_metavars(&[captured], &outer, &mut body)
            .unwrap();
        assert_eq!(context.bound_metavars.len(), 1);
        context
            .txn
            .assign_mvar(goal, nat_literal(7), AssignmentJustification::SyntheticHole)
            .unwrap();
        let alias = FVarId(Name::from_components(["alias"]));
        context
            .txn
            .lctx
            .add_let(alias.clone(), alias.0.clone(), nat_const(), body.value);
        let input = Expr::fvar(alias);
        let before = context.txn.clone();
        // Ordinary WHNF really settles the captured outer metavariable. The
        // stored local value still contains it, and needs another instantiation
        // before its head reduces. Neither assignment may reach the caller.
        let mut direct = context.clone();
        let pending = direct.whnf(&input).unwrap();
        assert!(pending.has_expr_mvar());
        assert_eq!(direct.whnf(&pending).unwrap(), nat_literal(7));
        assert_ne!(direct.txn.mvars, before.mvars);
        assert!(direct.bound_metavars.is_empty());

        let mut limited = context.clone();
        assert_eq!(
            model(&mut context).reduce_head_default(&input).unwrap(),
            nat_literal(7)
        );
        unchanged(&context, &before);
        let charged = context.txn.budget.heartbeats_consumed - before.budget.heartbeats_consumed;
        let ordinary = direct.txn.budget.heartbeats_consumed - before.budget.heartbeats_consumed;
        assert!(ordinary > 1 && charged >= ordinary);

        limited.txn.budget.max_heartbeats = before.budget.heartbeats_consumed + charged - 1;
        assert!(matches!(
            model(&mut limited).reduce_head_default(&input),
            Err(NatDefinitionElabError::Inference(
                SourceInferenceError::ResourceLimit
            ))
        ));
        unchanged(&limited, &before);
        assert!(limited.txn.budget.heartbeats_consumed > before.budget.heartbeats_consumed);
    }
}
