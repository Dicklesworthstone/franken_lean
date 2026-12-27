//! Typing a value from the declared types of what it mentions, without conversion.
//!
//! The kernel checks an assignment by inferring the value's type and comparing it with the
//! expected one. Most values need no computation for that: they apply constants and locals to
//! arguments whose declared types are, as they stand, the ones asked for. Here such a value gets
//! its type by the rules for constants, locals, literals, sorts and applications alone, and a type
//! fits only where it is equal to the required one up to the names of binders. The kernel's
//! conversion relates equal terms, so the kernel accepts whatever fits here. Anything else is left
//! to the kernel, and the finished declaration goes to it in any case.
//!
//! No type is built. A declared type stays as it is, with the universes and the arguments that it
//! is used with beside it ([`Stated`]), and two such types are compared in step. A universe that is
//! not known yet is equal to itself only, so what fits does so whatever it becomes.
use super::{Engine, UnificationError};
use crate::lctx::{LocalContext, LocalDecl};
use fln_core::expr::MVarId;
use fln_core::expr::{Expr, ExprNode, Literal};
use fln_core::level::{Level, LevelView};
use fln_core::name::Name;
use fln_env::constants::{ConstantInfo, DefinitionSafety};
use fln_env::environment::Environment;
use std::collections::{BTreeSet, HashSet};

/// Terms looked at for one value. Nothing is remembered, so a value with much sharing ends here.
const MAX_TERMS: u32 = 512;
/// Applications within applications.
const MAX_DEPTH: u32 = 32;

/// `term` with `levels` for the universe parameters `params` and with `args`, which have no loose
/// variables, for the binders around it: the last one for the innermost.
#[derive(Clone, Copy)]
struct Stated<'a> {
    term: &'a Expr,
    params: &'a [Name],
    levels: &'a [Level],
    args: &'a [&'a Expr],
}

impl<'a> Stated<'a> {
    fn as_it_stands(term: &'a Expr) -> Self {
        Self {
            term,
            params: &[],
            levels: &[],
            args: &[],
        }
    }

    fn at(self, term: &'a Expr) -> Self {
        Self { term, ..self }
    }

    /// Below `under` binders of its own: the argument that this is, if it is one.
    fn resolved(self, under: u32) -> Option<Self> {
        let ExprNode::BVar { idx } = self.term.node() else {
            return Some(self);
        };
        let Some(outer) = idx.checked_sub(under) else {
            return Some(self);
        };
        let place = self.args.len().checked_sub(outer as usize + 1)?;
        Some(Self::as_it_stands(self.args[place]))
    }

    /// Neither a universe nor an argument is to be filled in.
    fn is_plain(self, under: u32) -> bool {
        self.term.loose_bvar_range() <= under
            && (self.params.is_empty() || !self.term.has_level_param())
    }

    fn level(self, level: &Level) -> Option<Level> {
        if self.params.is_empty() || !level.has_param() {
            return Some(level.clone());
        }
        match level.view() {
            LevelView::Succ(inner) => self.level(inner)?.succ().ok(),
            LevelView::Max(left, right) => Level::max(self.level(left)?, self.level(right)?).ok(),
            LevelView::IMax(left, right) => Level::imax(self.level(left)?, self.level(right)?).ok(),
            LevelView::Param(name) => {
                let place = self.params.iter().position(|param| param == name)?;
                Some(self.levels[place].clone())
            }
            LevelView::Zero | LevelView::MVar(_) => Some(level.clone()),
        }
    }
}

/// `opaque` are the definitions that may not be unfolded.
struct Reading<'e> {
    env: &'e Environment,
    locals: &'e LocalContext,
    /// How many of `locals` are in scope.
    scope: usize,
    /// The locals whose types have holes and are not apparently types.
    unsettled: Vec<bool>,
    opaque: &'e BTreeSet<Name>,
    terms: u32,
}

impl Reading<'_> {
    fn visit(&mut self) -> Option<()> {
        self.terms += 1;
        (self.terms <= MAX_TERMS).then_some(())
    }

    /// `Some(())` where `value` has the type `wanted`; `None` where that is not apparent.
    fn fits(&mut self, value: &Expr, wanted: Stated<'_>, depth: u32) -> Option<()> {
        match value.node() {
            ExprNode::Lit { literal } => {
                self.visit()?;
                let carrier = match literal {
                    Literal::Nat(_) => "Nat",
                    Literal::Str(_) => "String",
                };
                matches!(wanted.resolved(0)?.term.node(), ExprNode::Const { name, levels }
                    if levels.is_empty() && crate::is_spelled(name, &[carrier]))
                .then_some(())
            }
            ExprNode::Sort { level } => {
                self.visit()?;
                let wanted = self.unwrapped(wanted)?;
                let ExprNode::Sort { level: above } = wanted.term.node() else {
                    return None;
                };
                let above = wanted.level(above)?;
                above.is_equiv(&level.clone().succ().ok()?).then_some(())
            }
            _ => self.with_type(value, depth, |reading, found| {
                let (found, wanted) = (reading.unwrapped(found)?, reading.unwrapped(wanted)?);
                reading.equal(found, wanted, 0)
            }),
        }
    }

    /// `Some(())` where `term` is a type; `None` where that is not apparent.
    fn is_type(&mut self, term: &Expr, depth: u32) -> Option<()> {
        match term.node() {
            ExprNode::Sort { .. } => self.visit(),
            ExprNode::ForallE {
                binder_type, body, ..
            } if depth < MAX_DEPTH && !body.has_loose_bvars() => {
                self.visit()?;
                self.is_type(binder_type, depth + 1)?;
                self.is_type(body, depth + 1)
            }
            _ => self.with_type(term, depth, |reading, found| {
                let found = reading.unwrapped(found)?;
                matches!(found.term.node(), ExprNode::Sort { .. }).then_some(())
            }),
        }
    }

    /// Hands to `then` the type of `value`, an application of a constant or a local, or one alone.
    fn with_type(
        &mut self,
        value: &Expr,
        depth: u32,
        then: impl FnOnce(&mut Self, Stated<'_>) -> Option<()>,
    ) -> Option<()> {
        if depth > MAX_DEPTH {
            return None;
        }
        self.visit()?;
        let mut head = value;
        let mut args = Vec::new();
        while let ExprNode::App { f, a } = head.node() {
            self.visit()?;
            args.push(a);
            head = f;
        }
        args.reverse();
        let stated = match head.node() {
            ExprNode::Const { name, levels } => {
                let info = self.env.find(name)?;
                let base = info.constant_val();
                if !is_safe(info) || base.level_params.len() != levels.len() {
                    return None;
                }
                Stated {
                    term: &base.type_,
                    params: &base.level_params,
                    levels,
                    args: &[],
                }
            }
            ExprNode::FVar { id } => {
                let local = self
                    .locals
                    .find(id)
                    .filter(|local| local.index < self.scope)?;
                let type_ = &local.type_;
                if type_.has_expr_mvar() || self.unsettled[local.index] {
                    return None;
                }
                Stated::as_it_stands(type_)
            }
            _ => return None,
        };
        let mut rest = stated.term;
        for (place, arg) in args.iter().enumerate() {
            let ExprNode::ForallE {
                binder_type, body, ..
            } = rest.node()
            else {
                return None;
            };
            let domain = Stated {
                term: binder_type,
                args: &args[..place],
                ..stated
            };
            self.fits(arg, domain, depth + 1)?;
            rest = body;
        }
        let found = Stated {
            term: rest,
            args: &args,
            ..stated
        };
        then(self, found)
    }

    /// The type that `outParam` and its like mark. They are definitions that return their first
    /// argument.
    fn unwrapped<'a>(&mut self, mut type_: Stated<'a>) -> Option<Stated<'a>> {
        loop {
            self.visit()?;
            type_ = type_.resolved(0)?;
            let mut head = type_.term;
            let mut first = None;
            let mut count = 0;
            while let ExprNode::App { f, a } = head.node() {
                first = Some(a);
                count += 1;
                head = f;
            }
            let (ExprNode::Const { name, .. }, Some(first)) = (head.node(), first) else {
                return Some(type_);
            };
            let marks = match count {
                1 => {
                    crate::is_spelled(name, &["outParam"])
                        || crate::is_spelled(name, &["semiOutParam"])
                }
                2 => {
                    crate::is_spelled(name, &["optParam"])
                        || crate::is_spelled(name, &["autoParam"])
                }
                _ => false,
            };
            if !marks || self.opaque.contains(name) {
                return Some(type_);
            }
            let mut body = &self.env.find_defn(name)?.value;
            for _ in 0..count {
                let ExprNode::Lam { body: inner, .. } = body.node() else {
                    return None;
                };
                body = inner;
            }
            if !matches!(body.node(), ExprNode::BVar { idx } if *idx == count - 1) {
                return None;
            }
            type_ = type_.at(first);
        }
    }

    /// Both are the same term up to the names of binders, once they are filled in.
    fn equal(&mut self, left: Stated<'_>, right: Stated<'_>, under: u32) -> Option<()> {
        self.visit()?;
        let (left, right) = (left.resolved(under)?, right.resolved(under)?);
        if left.is_plain(under) && right.is_plain(under) {
            return left.term.is_alpha_equiv(right.term).then_some(());
        }
        match (left.term.node(), right.term.node()) {
            (ExprNode::App { f, a }, ExprNode::App { f: g, a: b }) => {
                self.equal(left.at(f), right.at(g), under)?;
                self.equal(left.at(a), right.at(b), under)
            }
            (
                ExprNode::Const { name, levels },
                ExprNode::Const {
                    name: other,
                    levels: others,
                },
            ) => {
                let same = name == other && levels.len() == others.len();
                let mut pairs = levels.iter().zip(others);
                let level = |(one, two): (&Level, &Level)| {
                    Some(left.level(one)?.is_equiv(&right.level(two)?))
                };
                (same && pairs.all(|pair| level(pair) == Some(true))).then_some(())
            }
            (ExprNode::Sort { level }, ExprNode::Sort { level: other }) => left
                .level(level)?
                .is_equiv(&right.level(other)?)
                .then_some(()),
            (
                ExprNode::ForallE {
                    binder_type, body, ..
                },
                ExprNode::ForallE {
                    binder_type: domain,
                    body: other,
                    ..
                },
            )
            | (
                ExprNode::Lam {
                    binder_type, body, ..
                },
                ExprNode::Lam {
                    binder_type: domain,
                    body: other,
                    ..
                },
            ) => {
                self.equal(left.at(binder_type), right.at(domain), under)?;
                self.equal(left.at(body), right.at(other), under + 1)
            }
            _ => None,
        }
    }
}

/// A safe declaration may mention it.
fn is_safe(info: &ConstantInfo) -> bool {
    match info {
        ConstantInfo::Axiom(v) => !v.is_unsafe,
        ConstantInfo::Defn(v) => v.safety == DefinitionSafety::Safe,
        ConstantInfo::Opaque(v) => !v.is_unsafe,
        ConstantInfo::Induct(v) => !v.is_unsafe,
        ConstantInfo::Ctor(v) => !v.is_unsafe,
        ConstantInfo::Rec(v) => !v.is_unsafe,
        ConstantInfo::Thm(_) | ConstantInfo::Quot(_) => true,
    }
}

impl Engine<'_> {
    /// Whether it is apparent that `value` has the type `expected` in `locals`, the context of
    /// `target`. A local that the kernel has not accepted before must apparently have a type.
    pub(super) fn fits_as_stated(
        &mut self,
        target: &MVarId,
        value: &Expr,
        expected: &Expr,
        locals: &LocalContext,
    ) -> Result<bool, UnificationError> {
        let is_open = |term: &Expr| term.has_expr_mvar() || term.has_loose_bvars();
        if is_open(value)
            || is_open(expected)
            || matches!(
                value.node(),
                ExprNode::Lam { .. } | ExprNode::ForallE { .. }
            )
        {
            return Ok(false);
        }
        let (checked, seen) = self.checked_locals_mask(locals)?;
        let mut stated = LocalContext::new();
        let has_holes = |term: &Expr| term.has_expr_mvar() || term.has_level_mvar();
        let is_restated =
            checked < locals.len() || locals.decls().iter().any(|local| has_holes(&local.type_));
        if is_restated {
            for local in locals.decls() {
                if local.is_let() && !seen[local.index] {
                    return Ok(false);
                }
                let type_ = if has_holes(&local.type_) {
                    self.instantiate(&local.type_)?
                } else {
                    local.type_.clone()
                };
                stated.add_param(
                    local.id.clone(),
                    local.user_name.clone(),
                    type_,
                    local.binder_info,
                );
            }
        }
        let reducibility =
            crate::reducibility::table(&self.work.env).map_err(UnificationError::Reducibility)?;
        let mut reading = Reading {
            env: &self.work.env,
            locals: if is_restated { &stated } else { locals },
            scope: 0,
            unsettled: vec![false; locals.len()],
            opaque: reducibility.opaque_definitions(),
            terms: 0,
        };
        let unseen = |local: &&LocalDecl| !seen[local.index];
        let fits = stated
            .decls()
            .iter()
            .filter(unseen)
            .try_for_each(|local| {
                reading.scope = local.index;
                let is_type = reading.is_type(&local.type_, 0);
                if is_type.is_none() && has_holes(&local.type_) {
                    // It is asked about only if the value or its type mentions it.
                    reading.unsettled[local.index] = true;
                    return Some(());
                }
                is_type
            })
            .and_then(|()| {
                reading.scope = locals.len();
                reading.fits(value, Stated::as_it_stands(expected), 0)
            });
        let (terms, unsettled) = (reading.terms, reading.unsettled);
        for _ in 0..terms {
            self.meter.node()?;
        }
        if fits.is_none() {
            return Ok(false);
        }
        if checked < locals.len() {
            let mut taken = LocalContext::new();
            for local in stated.decls().iter().filter(unseen) {
                if !unsettled[local.index] {
                    // What a local depends on is looked up there.
                    self.scan(&local.type_)?;
                    let (id, name) = (local.id.clone(), local.user_name.clone());
                    taken.add_param(id, name, local.type_.clone(), local.binder_info);
                }
            }
            self.remember_checked_locals(target, checked, &seen, &HashSet::new(), &taken)?;
        }
        Ok(true)
    }
}

#[cfg(test)]
mod tests {
    use super::super::UnificationBudget;
    use super::*;
    use crate::mvar::MetavarKind;
    use crate::txn::ElabTxn;
    use fln_core::expr::{BinderInfo, FVarId, MVarId, NatLit};
    use fln_core::level::LMVarId;
    use fln_core::options::KVMap;
    use fln_env::constants::{AxiomVal, ConstantVal, DefinitionVal, ReducibilityHints};
    use fln_kernel::verdict::Budget;

    fn n(text: &str) -> Name {
        Name::from_components([text])
    }
    fn sort(level: u32) -> Expr {
        Expr::sort((0..level).fold(Level::zero(), |level, _| level.succ().unwrap()))
    }
    fn u() -> Level {
        Level::param(n("u"))
    }
    fn at(name: &str, level: Level) -> Expr {
        Expr::const_(n(name), vec![level])
    }
    fn c(name: &str) -> Expr {
        Expr::const_(n(name), Vec::new())
    }
    fn local(name: &str) -> Expr {
        Expr::fvar(FVarId(n(name)))
    }
    fn app(head: Expr, args: impl IntoIterator<Item = Expr>) -> Expr {
        args.into_iter().fold(head, Expr::app)
    }
    fn var(index: u32) -> Expr {
        Expr::bvar(index).unwrap()
    }
    fn pi(
        domains: impl IntoIterator<Item = Expr, IntoIter: DoubleEndedIterator>,
        body: Expr,
    ) -> Expr {
        domains.into_iter().rev().fold(body, |body, domain| {
            Expr::forall_e(n("x"), domain, body, BinderInfo::Default)
        })
    }

    /// `returns` is what the `semiOutParam` of this world gives for its argument.
    fn world(returns: Expr) -> Environment {
        let type_u = || Expr::sort(u().succ().unwrap());
        let out =
            |type_: Expr| Expr::app(at("outParam", u().succ().unwrap().succ().unwrap()), type_);
        let axiom = |name: &str, params: &[&str], type_: Expr, is_unsafe: bool| {
            let base = ConstantVal {
                name: n(name),
                level_params: params.iter().map(|param| n(param)).collect(),
                type_,
            };
            ConstantInfo::Axiom(AxiomVal { base, is_unsafe })
        };
        let marker = |name: &str, params: &[&str], domain: Expr, body: Expr| {
            let base = ConstantVal {
                name: n(name),
                level_params: params.iter().map(|param| n(param)).collect(),
                type_: pi([domain.clone()], domain.clone()),
            };
            ConstantInfo::Defn(DefinitionVal {
                base,
                value: Expr::lam(n("x"), domain, body, BinderInfo::Default),
                hints: ReducibilityHints::Abbrev,
                safety: DefinitionSafety::Safe,
                all: vec![n(name)],
            })
        };
        let env = crate::seed::bootstrap_nat_environment(Budget::DEFAULT).unwrap();
        [
            axiom("A", &[], sort(1), false),
            axiom("a", &[], c("A"), false),
            axiom("danger", &[], c("A"), true),
            axiom("P", &[], pi([c("A")], sort(0)), false),
            axiom("dep", &[], pi([c("A")], Expr::app(c("P"), var(0))), false),
            axiom("F", &["u"], pi([type_u()], type_u()), false),
            axiom(
                "mk",
                &["u"],
                pi([type_u(), var(0)], Expr::app(at("F", u()), var(1))),
                false,
            ),
            marker("outParam", &["u"], Expr::sort(u()), var(0)),
            marker("semiOutParam", &[], sort(1), returns),
            axiom("Op", &["u"], pi([type_u(), out(type_u())], type_u()), false),
            axiom(
                "op",
                &["u"],
                pi(
                    [
                        type_u(),
                        out(type_u()),
                        app(at("Op", u()), [var(1), var(0)]),
                        var(2),
                    ],
                    var(2),
                ),
                false,
            ),
            axiom("marked", &[], Expr::app(c("semiOutParam"), c("Nat")), false),
        ]
        .into_iter()
        .fold(env, |env, info| env.add_decl(info).unwrap())
    }

    /// Whether `?m : type_ := value` is accepted, and with how many questions to the kernel.
    fn assign(txn: &ElabTxn, value: &Expr, type_: &Expr, direct: bool) -> (bool, u64) {
        let mut txn = txn.clone();
        let id = MVarId(n("m"));
        let kind = MetavarKind::Natural;
        let locals = txn.lctx.clone();
        txn.mvars.declare(
            id.clone(),
            id.0.clone(),
            type_.clone(),
            locals,
            kind,
            0,
            None,
        );
        let mut budget = UnificationBudget::new(Budget::DEFAULT);
        budget.direct_types = direct;
        match txn.unify(&Expr::mvar(id), value, budget) {
            Ok(report) => (true, report.kernel_checks as u64),
            Err(_) => (false, 1),
        }
    }

    fn with_locals(env: Environment) -> ElabTxn {
        let mut txn = ElabTxn::new(env, KVMap::new(), 19);
        let one = || at("F", Level::zero());
        let instance = app(at("Op", Level::zero()), [c("A"), Expr::app(one(), c("A"))]);
        for (name, type_) in [
            ("x", c("A")),
            ("i", instance),
            ("h", Expr::app(c("P"), local("x"))),
        ] {
            let id = FVarId(n(name));
            txn.lctx
                .add_param(id.clone(), id.0.clone(), type_, BinderInfo::Default);
        }
        // The kernel has to see the locals once.
        let id = MVarId(n("first"));
        let locals = txn.lctx.clone();
        txn.mvars.declare(
            id.clone(),
            id.0.clone(),
            c("A"),
            locals,
            MetavarKind::Natural,
            0,
            None,
        );
        let budget = UnificationBudget::new(Budget::DEFAULT);
        let report = txn.unify(&Expr::mvar(id), &local("x"), budget).unwrap();
        assert!(report.kernel_checks > 0);
        txn
    }

    #[test]
    fn a_type_that_is_apparent_is_one_the_kernel_accepts() {
        let zero = Level::zero;
        let f = |type_: Expr| Expr::app(at("F", zero()), type_);
        let mk = |type_: Expr, value: Expr| app(at("mk", zero()), [type_, value]);
        let cases = [
            (c("a"), c("A")),
            (c("A"), sort(1)),
            (Expr::lit(Literal::Nat(NatLit::from_u64(3))), c("Nat")),
            (local("x"), c("A")),
            (local("h"), Expr::app(c("P"), local("x"))),
            (sort(1), sort(2)),
            (Expr::app(at("F", Level::one()), sort(1)), sort(2)),
            (mk(c("A"), local("x")), f(c("A"))),
            (mk(f(c("A")), mk(c("A"), c("a"))), f(f(c("A")))),
            (
                Expr::app(c("dep"), local("x")),
                Expr::app(c("P"), local("x")),
            ),
            (Expr::app(c("dep"), c("a")), Expr::app(c("P"), c("a"))),
            (
                app(
                    at("op", zero()),
                    [c("A"), f(c("A")), local("i"), local("x")],
                ),
                f(c("A")),
            ),
        ];
        let txn = with_locals(world(var(0)));
        let mut refused = 0;
        for (value, _) in &cases {
            for (_, type_) in &cases {
                let (accepted, _) = assign(&txn, value, type_, false);
                assert_eq!(
                    assign(&txn, value, type_, true).0,
                    accepted,
                    "{value:?} : {type_:?}"
                );
                refused += usize::from(!accepted);
            }
        }
        assert!(refused > cases.len());
        for (value, type_) in &cases {
            assert_eq!(assign(&txn, value, type_, true), (true, 0), "{value:?}");
        }
    }

    #[test]
    fn what_is_not_apparent_goes_to_the_kernel() {
        let txn = with_locals(world(var(0)));
        let identity = Expr::lam(n("y"), sort(1), var(0), BinderInfo::Default);
        let reduces = Expr::app(identity.clone(), c("A"));
        // A conversion, and a value whose head is not a constant or a local.
        for (value, type_) in [
            (c("a"), reduces.clone()),
            (reduces, sort(1)),
            (identity, pi([sort(1)], sort(1))),
        ] {
            let (accepted, asked) = assign(&txn, &value, &type_, true);
            assert!(accepted && asked > 0, "{value:?}");
        }
        assert!(!assign(&txn, &c("danger"), &c("A"), true).0);
        assert!(!assign(&txn, &app(c("dep"), [c("Nat")]), &sort(0), true).0);
        // Locals that the kernel has not seen are not trusted.
        let mut unseen = txn.clone();
        let id = FVarId(n("new"));
        let type_ = Expr::app(c("P"), c("Nat"));
        unseen
            .lctx
            .add_param(id.clone(), id.0.clone(), type_.clone(), BinderInfo::Default);
        assert!(!assign(&unseen, &local("new"), &type_, true).0);
    }

    /// The kernel need not see a local whose type is apparently one.
    #[test]
    fn a_local_is_taken_only_if_the_kernel_would_take_it() {
        let arrow = |domain: Expr, body: Expr| pi([domain], body);
        let out = Expr::app(at("outParam", Level::one().succ().unwrap()), sort(1));
        // The type of `new` in `(x : A) (new : _)`, and whether it is apparently a type.
        let cases = [
            (c("A"), true),
            (sort(1), true),
            (out, true),
            (Expr::app(c("P"), local("x")), true),
            (arrow(c("A"), Expr::app(c("P"), local("x"))), true),
            (arrow(c("A"), Expr::app(c("P"), var(0))), false),
            (Expr::app(c("P"), c("Nat")), false),
            (Expr::app(c("P"), local("new")), false),
            (arrow(c("A"), c("a")), false),
            (c("P"), false),
            (c("a"), false),
            (local("x"), false),
            (c("missing"), false),
        ];
        let mut refused = 0;
        for (type_, apparent) in cases {
            let mut txn = ElabTxn::new(world(var(0)), KVMap::new(), 19);
            for (name, type_) in [("x", c("A")), ("new", type_.clone())] {
                let id = FVarId(n(name));
                txn.lctx
                    .add_param(id.clone(), id.0.clone(), type_, BinderInfo::Default);
            }
            let (accepted, _) = assign(&txn, &local("x"), &c("A"), false);
            let (direct, asked) = assign(&txn, &local("x"), &c("A"), true);
            assert_eq!(direct, accepted, "{type_:?}");
            assert_eq!(direct && asked == 0, apparent, "{type_:?}");
            refused += usize::from(!accepted);
        }
        assert_eq!(refused, 7);
        // Nor is a type taken that mentions a local after it. What becomes of it, the kernel says.
        let mut txn = ElabTxn::new(world(var(0)), KVMap::new(), 19);
        for (name, type_) in [("h", Expr::app(c("P"), local("x"))), ("x", c("A"))] {
            let id = FVarId(n(name));
            txn.lctx
                .add_param(id.clone(), id.0.clone(), type_, BinderInfo::Default);
        }
        let (accepted, _) = assign(&txn, &local("x"), &c("A"), false);
        let (direct, asked) = assign(&txn, &local("x"), &c("A"), true);
        assert_eq!(direct, accepted);
        assert!(asked > 0);
    }

    /// What was apparent once is not looked at again, whoever asks next.
    #[test]
    fn a_local_that_was_taken_is_remembered() {
        let mut txn = ElabTxn::new(world(var(0)), KVMap::new(), 19);
        for (name, type_) in [
            ("x", c("A")),
            ("h", Expr::app(c("P"), local("x"))),
            ("g", pi([Expr::app(c("P"), local("x"))], c("A"))),
        ] {
            let id = FVarId(n(name));
            txn.lctx
                .add_param(id.clone(), id.0.clone(), type_, BinderInfo::Default);
        }
        let id = MVarId(n("first"));
        let locals = txn.lctx.clone();
        let kind = MetavarKind::Natural;
        txn.mvars
            .declare(id.clone(), id.0.clone(), c("A"), locals, kind, 0, None);
        let mut budget = UnificationBudget::new(Budget::DEFAULT);
        budget.direct_types = true;
        let report = txn.unify(&Expr::mvar(id), &local("x"), budget).unwrap();
        assert_eq!(report.kernel_checks, 0);
        assert_eq!(txn.checked_locals.as_ref().unwrap().prefix_len(), 3);
        // The next value needs the kernel, which takes the locals as they are.
        let identity = Expr::lam(n("y"), sort(1), var(0), BinderInfo::Default);
        let reduces = Expr::app(identity, c("A"));
        let (accepted, asked) = assign(&txn, &Expr::app(local("g"), local("h")), &reduces, true);
        assert!(accepted && asked > 0);
    }

    /// `{x : Option {a // p a}}` in a header: no choice of both universes for themselves makes the
    /// type of `x` a type. It is one if `max 1 ?u` is `?v + 1`, which is not known yet.
    #[test]
    fn a_local_with_a_stuck_universe_refuses_only_what_mentions_it() {
        let hole = |name: &str| Level::mvar(LMVarId(n(name)));
        let subtype = ConstantVal {
            name: n("Sub"),
            level_params: vec![n("u")],
            type_: pi(
                [Expr::sort(u())],
                Expr::sort(Level::max(Level::one(), u()).unwrap()),
            ),
        };
        let some = ConstantVal {
            name: n("Some"),
            level_params: vec![n("u")],
            type_: Expr::sort(u()),
        };
        let env = [subtype, some]
            .into_iter()
            .fold(world(var(0)), |env, base| {
                let is_unsafe = false;
                env.add_decl(ConstantInfo::Axiom(AxiomVal { base, is_unsafe }))
                    .unwrap()
            });
        // It may mention another local, or none.
        for part in [local("B"), at("Some", hole("u"))] {
            refuses_only_what_mentions_it(&env, part);
        }
    }

    fn refuses_only_what_mentions_it(env: &Environment, part: Expr) {
        let hole = |name: &str| Level::mvar(LMVarId(n(name)));
        let stuck = Expr::app(at("F", hole("v")), Expr::app(at("Sub", hole("u")), part));
        let mut txn = ElabTxn::new(env.clone(), KVMap::new(), 19);
        for (name, type_) in [
            ("B", Expr::sort(hole("u"))),
            ("x", stuck.clone()),
            ("y", c("A")),
        ] {
            let id = FVarId(n(name));
            txn.lctx
                .add_param(id.clone(), id.0.clone(), type_, BinderInfo::Default);
        }
        assert_eq!(assign(&txn, &local("y"), &c("A"), true), (true, 0));
        let (accepted, asked) = assign(&txn, &local("y"), &c("A"), false);
        assert!(accepted && asked > 0);
        for direct in [false, true] {
            assert!(!assign(&txn, &local("x"), &stuck, direct).0);
        }

        // Nobody has seen it yet. What is known of the others says nothing about it.
        for direct in [false, true] {
            for (v, fits) in [(0, true), (2, false)] {
                let mut later = txn.clone();
                let id = MVarId(n("first"));
                let locals = later.lctx.clone();
                let kind = MetavarKind::Natural;
                later
                    .mvars
                    .declare(id.clone(), id.0.clone(), c("A"), locals, kind, 0, None);
                let mut budget = UnificationBudget::new(Budget::DEFAULT);
                budget.direct_types = direct;
                later.unify(&Expr::mvar(id), &local("y"), budget).unwrap();
                // Whoever asks about it while nothing more is known is not told that it was checked.
                for direct in [false, true] {
                    assert!(!assign(&later, &local("x"), &stuck, direct).0);
                }
                let level = (0..v).fold(Level::zero(), |level, _| level.succ().unwrap());
                later.universes.assign(LMVarId(n("u")), Level::one());
                later.universes.assign(LMVarId(n("v")), level);
                for direct in [false, true] {
                    assert_eq!(assign(&later, &local("x"), &stuck, direct).0, fits, "{v}");
                    assert_eq!(assign(&later, &local("y"), &c("A"), direct).0, fits, "{v}");
                }
            }
        }
    }

    /// An open universe is equal to itself and to no other.
    #[test]
    fn what_fits_with_open_universes_does_so_whatever_they_become() {
        let hole = |name: &str| Level::mvar(LMVarId(n(name)));
        let f = |level: Level| Expr::app(at("F", level), local("T"));
        let mut txn = ElabTxn::new(world(var(0)), KVMap::new(), 19);
        for (name, type_) in [
            ("T", Expr::sort(hole("u").succ().unwrap())),
            ("t", local("T")),
        ] {
            let id = FVarId(n(name));
            txn.lctx
                .add_param(id.clone(), id.0.clone(), type_, BinderInfo::Default);
        }
        let mk = |level: Level| app(at("mk", level), [local("T"), local("t")]);
        assert_eq!(assign(&txn, &local("t"), &local("T"), true), (true, 0));
        // The two types are made equal first, which decides `?w` in the second.
        for type_ in [f(hole("u")), f(hole("w"))] {
            assert_eq!(assign(&txn, &mk(hole("u")), &type_, true), (true, 0));
            assert!(assign(&txn, &mk(hole("u")), &type_, false).0);
        }
        for (value, type_) in [
            (mk(hole("w")), f(hole("w"))),
            (mk(Level::zero()), f(Level::zero())),
        ] {
            let (accepted, _) = assign(&txn, &value, &type_, false);
            let (direct, asked) = assign(&txn, &value, &type_, true);
            assert_eq!(direct, accepted, "{value:?} : {type_:?}");
            assert!(asked > 0, "{value:?} : {type_:?}");
        }
    }

    /// `semiOutParam` marks a type only where it returns it.
    #[test]
    fn a_marker_is_read_through_only_if_it_returns_its_argument() {
        let marking = with_locals(world(var(0)));
        assert_eq!(assign(&marking, &c("marked"), &c("Nat"), true), (true, 0));
        let other = with_locals(world(c("Nat")));
        let (accepted, asked) = assign(&other, &c("marked"), &c("Nat"), true);
        assert!(accepted && asked > 0);
        let wrong = with_locals(world(c("A")));
        assert!(!assign(&wrong, &c("marked"), &c("Nat"), true).0);
        assert!(assign(&wrong, &c("marked"), &c("A"), true).0);
    }
}
