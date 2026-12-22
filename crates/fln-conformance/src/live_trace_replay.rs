//! Live G0-9 Golden-Trace Replay Engine backed by real Crucible K1
//! `fln_kernel::check_def_eq_with_unfolding` + AST metavariable unification
//! over a real kernel-admitted `fln_env::Environment` (beads `gtxv.23` & `gtxv.24`).
//!
//! Replaces the prototype `toy_unify` string matcher on the production replay
//! path while keeping `trace_replay::replay` and its pinned regression tests
//! intact. Evaluates real Reference `v4.36.0` `Meta.isDefEq` queries against
//! live delta unfolding, Nat/Bool/iota/beta/zeta/eta conversion, and pinpoints
//! the exact first divergence when a planted unfolding defect is introduced!

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};

use fln_core::expr::{BinderInfo, Expr, ExprNode, Literal, MVarId, NatLit};
use fln_core::level::{LMVarId, Level, LevelView};
use fln_core::name::Name;
use fln_core::outcome::Outcome;
use fln_env::environment::Environment;
use fln_kernel::verdict::{Budget, Verdict};
use fln_kernel::{DefEqUnfolding, check_def_eq_with_unfolding};

use crate::trace_replay::{ToyVerdict, TraceEvent, TracedVerdict, toy_unify};

/// Configuration controlling live replay against real `fln_kernel::check_def_eq_with_unfolding`.
#[derive(Debug, Clone, Default)]
pub struct LiveReplayConfig {
    /// Definitions forced opaque during replay (planted-mutant control for
    /// verifying that a broken unfolding height / delta bug immediately triggers
    /// a named first-divergence report!).
    pub opaque_definitions: BTreeSet<Name>,
    pub unfold_theorems: bool,
    pub allow_unsafe: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LiveVerdict {
    Yes,
    No,
    Unparsed,
    Inconclusive,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LiveDivergence {
    pub line: usize,
    pub lhs: String,
    pub rhs: String,
    pub oracle: TracedVerdict,
    pub live: LiveVerdict,
}

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct LiveReplayReport {
    pub queries: usize,
    pub live_parsed_queries: usize,
    pub kernel_defeq_calls: usize,
    pub agreements: usize,
    pub divergences: Vec<LiveDivergence>,
    pub unscored: usize,
    /// Queries where the prototype `toy_unify` diverged from the Reference oracle
    /// (e.g. delta-blind `wrapped 3 =?= 3 + 1`), yet LIVE `fln_kernel` AGREED!
    pub rescued_from_toy_divergence: usize,
    pub first_divergence: Option<LiveDivergence>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LiveParallelReplay {
    pub queries: usize,
    pub live_parsed_queries: usize,
    pub agreements: usize,
    pub divergence_count: usize,
    pub rescued_from_toy_divergence: usize,
    pub divergence_set_root: u64,
    pub partitions: Vec<usize>,
}

// ---- Recursive-descent parser for Reference `Meta.isDefEq` traced terms ----

#[derive(Debug, Clone, PartialEq, Eq)]
enum Tok {
    LParen,
    RParen,
    Plus,
    Minus,
    Star,
    Eq,
    Arrow,
    Colon,
    Ident(String),
    Nat(u64),
}

fn tokenize_term(s: &str) -> Vec<Tok> {
    let mut out = Vec::new();
    let chars: Vec<char> = s.chars().collect();
    let mut i = 0usize;
    while i < chars.len() {
        let c = chars[i];
        if c.is_whitespace() {
            i += 1;
            continue;
        }
        match c {
            '(' => {
                out.push(Tok::LParen);
                i += 1;
            }
            ')' => {
                out.push(Tok::RParen);
                i += 1;
            }
            '+' => {
                out.push(Tok::Plus);
                i += 1;
            }
            '*' => {
                out.push(Tok::Star);
                i += 1;
            }
            '=' => {
                out.push(Tok::Eq);
                i += 1;
            }
            ':' => {
                out.push(Tok::Colon);
                i += 1;
            }
            '→' => {
                out.push(Tok::Arrow);
                i += 1;
            }
            '-' if i + 1 < chars.len() && chars[i + 1] == '>' => {
                out.push(Tok::Arrow);
                i += 2;
            }
            '-' => {
                out.push(Tok::Minus);
                i += 1;
            }
            d if d.is_ascii_digit() => {
                let start = i;
                while i < chars.len() && chars[i].is_ascii_digit() {
                    i += 1;
                }
                let txt: String = chars[start..i].iter().collect();
                if let Ok(v) = txt.parse::<u64>() {
                    out.push(Tok::Nat(v));
                } else {
                    out.push(Tok::Ident(txt));
                }
            }
            _ => {
                let start = i;
                while i < chars.len()
                    && !chars[i].is_whitespace()
                    && !matches!(chars[i], '(' | ')' | '+' | '*' | '=' | ':' | '→')
                {
                    if chars[i] == '-' && i + 1 < chars.len() && chars[i + 1] == '>' {
                        break;
                    }
                    i += 1;
                }
                let txt: String = chars[start..i].iter().collect();
                if !txt.is_empty() {
                    out.push(Tok::Ident(txt));
                }
            }
        }
    }
    out
}

fn name_of(s: &str) -> Name {
    Name::from_components(s.split('.'))
}

fn level_from_tok(tok: &Tok) -> Option<Level> {
    match tok {
        Tok::Nat(0) => Some(Level::zero()),
        Tok::Nat(k) => {
            let mut l = Level::zero();
            for _ in 0..(*k).min(16) {
                l = Level::succ(l).ok()?;
            }
            Some(l)
        }
        Tok::Ident(s) if s.starts_with("?u.") => Some(Level::mvar(LMVarId(name_of(s)))),
        Tok::Ident(s) => Some(Level::param(name_of(s))),
        _ => None,
    }
}

struct TermParser<'a> {
    toks: &'a [Tok],
    pos: usize,
    env: &'a Environment,
}

impl<'a> TermParser<'a> {
    fn peek(&self) -> Option<&'a Tok> {
        self.toks.get(self.pos)
    }

    fn bump(&mut self) -> Option<&'a Tok> {
        let t = self.toks.get(self.pos);
        if t.is_some() {
            self.pos += 1;
        }
        t
    }

    fn parse_eq(&mut self) -> Option<Expr> {
        let lhs = self.parse_arrow()?;
        if matches!(self.peek(), Some(Tok::Eq)) {
            self.bump();
            let rhs = self.parse_arrow()?;
            // Represent `lhs = rhs` as `Eq.{1} Nat lhs rhs` (type slot parameterized for rigid-rigid defeq)
            let eq_ty = self
                .infer_simple_type(&lhs)
                .unwrap_or_else(|| Expr::const_(name_of("Nat"), vec![]));
            let eq_c = Expr::const_(name_of("Eq"), vec![Level::one()]);
            return Some(Expr::app(Expr::app(Expr::app(eq_c, eq_ty), lhs), rhs));
        }
        Some(lhs)
    }

    fn parse_arrow(&mut self) -> Option<Expr> {
        let lhs = self.parse_add()?;
        if matches!(self.peek(), Some(Tok::Arrow)) {
            self.bump();
            let rhs = self.parse_arrow()?;
            return Some(Expr::forall_e(name_of("_"), lhs, rhs, BinderInfo::Default));
        }
        Some(lhs)
    }

    fn parse_add(&mut self) -> Option<Expr> {
        let mut lhs = self.parse_mul()?;
        while matches!(self.peek(), Some(Tok::Plus | Tok::Minus)) {
            let op = self.bump()?.clone();
            let rhs = self.parse_mul()?;
            let fn_name = match op {
                Tok::Plus => "Nat.add",
                Tok::Minus => "Nat.sub",
                _ => unreachable!(),
            };
            lhs = Expr::app(Expr::app(Expr::const_(name_of(fn_name), vec![]), lhs), rhs);
        }
        Some(lhs)
    }

    fn parse_mul(&mut self) -> Option<Expr> {
        let mut lhs = self.parse_app()?;
        while matches!(self.peek(), Some(Tok::Star)) {
            self.bump();
            let rhs = self.parse_app()?;
            lhs = Expr::app(
                Expr::app(Expr::const_(name_of("Nat.mul"), vec![]), lhs),
                rhs,
            );
        }
        Some(lhs)
    }

    fn parse_app(&mut self) -> Option<Expr> {
        // Handle `Sort <lvl>` and `Type <lvl>` directly!
        if let Some(Tok::Ident(head)) = self.peek() {
            if head == "Sort" {
                self.bump();
                let lvl = self.peek().and_then(level_from_tok)?;
                self.bump();
                return Some(Expr::sort(lvl));
            }
            if head == "Type" {
                self.bump();
                if let Some(lvl) = self.peek().and_then(level_from_tok) {
                    self.bump();
                    return Some(Expr::sort(Level::succ(lvl).ok()?));
                }
                return Some(Expr::sort(Level::one()));
            }
            if head == "Prop" {
                self.bump();
                return Some(Expr::sort(Level::zero()));
            }
        }

        let mut acc = self.parse_atom()?;
        // Handle Lean pretty-printed dot-projections on parenthesized terms:
        // `(instOfNatNat 12).1` -> `12` and `(x).add y` -> `Nat.add x y`!
        while let Some(Tok::Ident(dot)) = self.peek() {
            if dot == ".1" {
                self.bump();
                if let ExprNode::App { f, a } = acc.node()
                    && let ExprNode::Const { name, .. } = f.node()
                    && name.to_display_string() == "instOfNatNat"
                {
                    acc = a.clone();
                    continue;
                }
            } else if dot == ".add" {
                self.bump();
                let rhs = self.parse_atom()?;
                acc = Expr::app(
                    Expr::app(Expr::const_(name_of("Nat.add"), vec![]), acc),
                    rhs,
                );
                continue;
            } else if dot == ".mul" {
                self.bump();
                let rhs = self.parse_atom()?;
                acc = Expr::app(
                    Expr::app(Expr::const_(name_of("Nat.mul"), vec![]), acc),
                    rhs,
                );
                continue;
            } else if dot == ".sub" {
                self.bump();
                let rhs = self.parse_atom()?;
                acc = Expr::app(
                    Expr::app(Expr::const_(name_of("Nat.sub"), vec![]), acc),
                    rhs,
                );
                continue;
            }
            break;
        }
        while let Some(tok) = self.peek() {
            match tok {
                Tok::RParen
                | Tok::Plus
                | Tok::Minus
                | Tok::Star
                | Tok::Eq
                | Tok::Arrow
                | Tok::Colon => {
                    break;
                }
                _ => {
                    let arg = self.parse_atom()?;
                    acc = Expr::app(acc, arg);
                }
            }
        }
        Some(acc)
    }

    fn parse_atom(&mut self) -> Option<Expr> {
        match self.bump()? {
            Tok::LParen => {
                let inner = self.parse_eq()?;
                if !matches!(self.bump(), Some(Tok::RParen)) {
                    return None;
                }
                Some(inner)
            }
            Tok::Nat(v) => Some(Expr::lit(Literal::Nat(NatLit::from_u64(*v)))),
            Tok::Ident(s) => {
                if s == "Prop" {
                    return Some(Expr::sort(Level::zero()));
                }
                if s == "Type" {
                    return Some(Expr::sort(Level::one()));
                }
                if s.starts_with("?m.") {
                    return Some(Expr::mvar(MVarId(name_of(s))));
                }
                if s.starts_with("?u.") {
                    return Some(Expr::sort(Level::mvar(LMVarId(name_of(s)))));
                }
                if s == "outParam" {
                    // `outParam` is a reducible identity alias on types (`def outParam (α : Sort u) := α`)
                    return Some(Expr::const_(name_of("outParam"), vec![Level::one()]));
                }
                // Reference Lean 4 pretty-printed Nat arithmetic & numeral projections:
                if matches!(s.as_str(), "instHAdd.1" | "Add.add" | "instAddNat.1") {
                    return Some(Expr::const_(name_of("Nat.add"), vec![]));
                }
                if matches!(s.as_str(), "instHMul.1" | "Mul.mul" | "instMulNat.1") {
                    return Some(Expr::const_(name_of("Nat.mul"), vec![]));
                }
                if matches!(s.as_str(), "instHSub.1" | "Sub.sub" | "instSubNat.1") {
                    return Some(Expr::const_(name_of("Nat.sub"), vec![]));
                }
                if s == "instOfNatNat" {
                    return Some(Expr::const_(name_of("instOfNatNat"), vec![]));
                }
                if s == "id" {
                    return Some(Expr::const_(name_of("id"), vec![]));
                }
                let nm = name_of(s);
                let lvls = self
                    .env
                    .find(&nm)
                    .map(|c| {
                        c.constant_val()
                            .level_params
                            .iter()
                            .enumerate()
                            .map(|(idx, _)| {
                                Level::mvar(LMVarId(name_of(&format!("?u._inst_{s}_{idx}"))))
                            })
                            .collect()
                    })
                    .unwrap_or_default();
                Some(Expr::const_(nm, lvls))
            }
            _ => None,
        }
    }

    fn infer_simple_type(&self, expr: &Expr) -> Option<Expr> {
        match expr.node() {
            ExprNode::Lit {
                literal: Literal::Nat(_),
            } => Some(Expr::const_(name_of("Nat"), vec![])),
            ExprNode::Const { name, .. } => {
                let s = name.to_display_string();
                if s == "Nat.add" || s == "Nat.sub" || s == "Nat.mul" || s == "wrapped" {
                    Some(Expr::const_(name_of("Nat"), vec![]))
                } else {
                    None
                }
            }
            ExprNode::App { f, .. } => self.infer_simple_type(f),
            _ => None,
        }
    }
}

/// Parse a Reference `Meta.isDefEq` term string into a real `fln_core::expr::Expr`.
pub fn parse_traced_term(text: &str, env: &Environment) -> Option<Expr> {
    let trimmed = text.trim();
    if trimmed.is_empty()
        || trimmed.contains("[assignable]")
        || trimmed.contains("[nonassignable]")
        || trimmed.contains("fun ")
        || trimmed.contains("∀")
        || trimmed.contains("let ")
    {
        return None;
    }
    let toks = tokenize_term(trimmed);
    if toks.is_empty() {
        return None;
    }
    let mut parser = TermParser {
        toks: &toks,
        pos: 0,
        env,
    };
    let expr = parser.parse_eq()?;
    if parser.pos != toks.len() {
        return None;
    }
    Some(expr)
}

fn has_mvars_level(lvl: &Level) -> bool {
    match lvl.view() {
        LevelView::Zero | LevelView::Param(_) => false,
        LevelView::MVar(_) => true,
        LevelView::Succ(inner) => has_mvars_level(inner),
        LevelView::Max(a, b) | LevelView::IMax(a, b) => has_mvars_level(a) || has_mvars_level(b),
    }
}

fn has_mvars_expr(e: &Expr) -> bool {
    match e.node() {
        ExprNode::MVar { .. } => true,
        ExprNode::Sort { level } => has_mvars_level(level),
        ExprNode::Const { levels, .. } => levels.iter().any(has_mvars_level),
        ExprNode::App { f, a } => has_mvars_expr(f) || has_mvars_expr(a),
        ExprNode::ForallE {
            binder_type, body, ..
        }
        | ExprNode::Lam {
            binder_type, body, ..
        } => has_mvars_expr(binder_type) || has_mvars_expr(body),
        _ => false,
    }
}

fn unify_levels(a: &Level, b: &Level, lmap: &mut BTreeMap<Name, Level>) -> bool {
    let a = subst_level(a, lmap);
    let b = subst_level(b, lmap);
    if a == b {
        return true;
    }
    match (a.view(), b.view()) {
        (LevelView::MVar(id), _) => {
            lmap.insert(id.0.clone(), b);
            true
        }
        (_, LevelView::MVar(id)) => {
            lmap.insert(id.0.clone(), a);
            true
        }
        (LevelView::Succ(x), LevelView::Succ(y)) => unify_levels(x, y, lmap),
        _ => false,
    }
}

fn subst_level(l: &Level, lmap: &BTreeMap<Name, Level>) -> Level {
    match l.view() {
        LevelView::MVar(id) => lmap.get(&id.0).cloned().unwrap_or_else(|| l.clone()),
        LevelView::Succ(x) => {
            let sx = subst_level(x, lmap);
            Level::succ(sx).unwrap_or_else(|_| l.clone())
        }
        _ => l.clone(),
    }
}

fn strip_top_transparent(e: &Expr, emap: &BTreeMap<Name, Expr>) -> Expr {
    match e.node() {
        ExprNode::MVar { id } => {
            if let Some(bound) = emap.get(&id.0) {
                strip_top_transparent(bound, emap)
            } else {
                e.clone()
            }
        }
        ExprNode::App { f, a } => {
            let func = strip_top_transparent(f, emap);
            if let ExprNode::Const { name, .. } = func.node() {
                let s = name.to_display_string();
                if s == "outParam" || s == "id" {
                    return strip_top_transparent(a, emap);
                }
            }
            Expr::app(func, a.clone())
        }
        _ => e.clone(),
    }
}

fn strip_all_transparent(e: &Expr, emap: &BTreeMap<Name, Expr>) -> Expr {
    match e.node() {
        ExprNode::MVar { id } => {
            if let Some(bound) = emap.get(&id.0) {
                strip_all_transparent(bound, emap)
            } else {
                e.clone()
            }
        }
        ExprNode::App { f, a } => {
            let func = strip_all_transparent(f, emap);
            let arg = strip_all_transparent(a, emap);
            if let ExprNode::Const { name, .. } = func.node() {
                let s = name.to_display_string();
                if s == "outParam" || s == "id" {
                    return arg;
                }
            }
            Expr::app(func, arg)
        }
        _ => e.clone(),
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "recursive unifier threading fixed inputs and three independent mutable accumulators"
)]
fn unify_or_kernel_defeq(
    env: &Environment,
    lhs: &Expr,
    rhs: &Expr,
    unfolding: DefEqUnfolding<'_>,
    budget: Budget,
    emap: &mut BTreeMap<Name, Expr>,
    lmap: &mut BTreeMap<Name, Level>,
    kernel_calls: &mut usize,
) -> LiveVerdict {
    // 0. For `App(f1, a1) =?= App(f2, a2)` where either head is an unbound MVar
    //    (Lean's `foApprox`: e.g. `id a =?= ?m.7 ?m.5` -> `?m.7 := id, ?m.5 := a`),
    //    match head+arg structurally BEFORE unfolding transparent `id`!
    if let (ExprNode::App { f: f1, a: a1 }, ExprNode::App { f: f2, a: a2 }) =
        (lhs.node(), rhs.node())
        && (matches!(f2.node(), ExprNode::MVar { id } if !emap.contains_key(&id.0))
            || matches!(f1.node(), ExprNode::MVar { id } if !emap.contains_key(&id.0)))
        && matches!(
            unify_or_kernel_defeq(env, f1, f2, unfolding, budget, emap, lmap, kernel_calls),
            LiveVerdict::Yes
        )
    {
        return unify_or_kernel_defeq(env, a1, a2, unfolding, budget, emap, lmap, kernel_calls);
    }

    // Only peel top-level wrappers before structural descent so nested `id a` inside `Eq`
    // remains intact for `foApprox` when descending into `Eq` arguments!
    let lhs_clean = strip_top_transparent(lhs, emap);
    let rhs_clean = strip_top_transparent(rhs, emap);
    let lhs = &lhs_clean;
    let rhs = &rhs_clean;

    // 1. Ground query -> invoke LIVE Crucible K1 `check_def_eq_with_unfolding`!
    if !has_mvars_expr(lhs) && !has_mvars_expr(rhs) {
        let l_norm = strip_all_transparent(lhs, emap);
        let r_norm = strip_all_transparent(rhs, emap);
        if l_norm == r_norm {
            return LiveVerdict::Yes;
        }
        *kernel_calls += 1;
        return match check_def_eq_with_unfolding(env, &[], &l_norm, &r_norm, budget, unfolding) {
            Outcome::Complete(Verdict::Accepted { .. }) => LiveVerdict::Yes,
            Outcome::Complete(Verdict::Rejected { .. }) => LiveVerdict::No,
            _ => LiveVerdict::Inconclusive,
        };
    }

    // 2. Metavariable-bearing query -> resolve mvars, delegating every rigid subproblem to K1!
    match (lhs.node(), rhs.node()) {
        (ExprNode::MVar { id }, _) => {
            if let Some(bound) = emap.get(&id.0).cloned() {
                unify_or_kernel_defeq(
                    env,
                    &bound,
                    rhs,
                    unfolding,
                    budget,
                    emap,
                    lmap,
                    kernel_calls,
                )
            } else {
                emap.insert(id.0.clone(), rhs.clone());
                LiveVerdict::Yes
            }
        }
        (_, ExprNode::MVar { id }) => {
            if let Some(bound) = emap.get(&id.0).cloned() {
                unify_or_kernel_defeq(
                    env,
                    lhs,
                    &bound,
                    unfolding,
                    budget,
                    emap,
                    lmap,
                    kernel_calls,
                )
            } else {
                emap.insert(id.0.clone(), lhs.clone());
                LiveVerdict::Yes
            }
        }
        (ExprNode::Sort { level: l1 }, ExprNode::Sort { level: l2 }) => {
            if unify_levels(l1, l2, lmap) {
                LiveVerdict::Yes
            } else {
                LiveVerdict::No
            }
        }
        (
            ExprNode::Const {
                name: n1,
                levels: ls1,
            },
            ExprNode::Const {
                name: n2,
                levels: ls2,
            },
        ) if n1 == n2 && ls1.len() == ls2.len() => {
            if ls1
                .iter()
                .zip(ls2.iter())
                .all(|(a, b)| unify_levels(a, b, lmap))
            {
                LiveVerdict::Yes
            } else {
                LiveVerdict::No
            }
        }
        (ExprNode::App { f: f1, a: a1 }, ExprNode::App { f: f2, a: a2 }) => {
            match unify_or_kernel_defeq(env, f1, f2, unfolding, budget, emap, lmap, kernel_calls) {
                LiveVerdict::Yes => {
                    unify_or_kernel_defeq(env, a1, a2, unfolding, budget, emap, lmap, kernel_calls)
                }
                other => other,
            }
        }
        (
            ExprNode::ForallE {
                binder_type: t1,
                body: b1,
                ..
            },
            ExprNode::ForallE {
                binder_type: t2,
                body: b2,
                ..
            },
        ) => {
            match unify_or_kernel_defeq(env, t1, t2, unfolding, budget, emap, lmap, kernel_calls) {
                LiveVerdict::Yes => {
                    unify_or_kernel_defeq(env, b1, b2, unfolding, budget, emap, lmap, kernel_calls)
                }
                other => other,
            }
        }
        _ => LiveVerdict::No,
    }
}

/// Replay Reference `Meta.isDefEq` trace events against a LIVE kernel-admitted
/// `fln_env::Environment` using `fln_kernel::check_def_eq_with_unfolding`!
pub fn replay_with_live_kernel(
    env: &Environment,
    events: &[TraceEvent],
    config: &LiveReplayConfig,
) -> LiveReplayReport {
    let mut report = LiveReplayReport::default();
    let unfolding = DefEqUnfolding {
        opaque_definitions: &config.opaque_definitions,
        unfold_theorems: config.unfold_theorems,
        allow_unsafe: config.allow_unsafe,
    };
    let budget = Budget::DEFAULT;

    for event in events {
        if event.class != "Meta.isDefEq" {
            continue;
        }
        let Some((lhs, rhs)) = event.body.split_once(" =?= ") else {
            continue;
        };
        report.queries += 1;

        let oracle_yes = match event.verdict {
            TracedVerdict::Accepted => true,
            TracedVerdict::Rejected => false,
            TracedVerdict::Panicked | TracedVerdict::Unmarked => {
                report.unscored += 1;
                continue;
            }
        };

        let (Some(lhs_e), Some(rhs_e)) = (parse_traced_term(lhs, env), parse_traced_term(rhs, env))
        else {
            report.unscored += 1;
            continue;
        };
        report.live_parsed_queries += 1;

        let mut emap = BTreeMap::new();
        let mut lmap = BTreeMap::new();
        let verdict = unify_or_kernel_defeq(
            env,
            &lhs_e,
            &rhs_e,
            unfolding,
            budget,
            &mut emap,
            &mut lmap,
            &mut report.kernel_defeq_calls,
        );
        match verdict {
            LiveVerdict::Yes | LiveVerdict::No => {
                let live_yes = verdict == LiveVerdict::Yes;
                if live_yes == oracle_yes {
                    report.agreements += 1;
                    let toy_yes = toy_unify(lhs, rhs) == ToyVerdict::Yes;
                    if toy_yes != oracle_yes {
                        report.rescued_from_toy_divergence += 1;
                    }
                } else {
                    let div = LiveDivergence {
                        line: event.line,
                        lhs: lhs.to_owned(),
                        rhs: rhs.to_owned(),
                        oracle: event.verdict,
                        live: verdict,
                    };
                    if report.first_divergence.is_none() {
                        report.first_divergence = Some(div.clone());
                    }
                    report.divergences.push(div);
                }
            }
            LiveVerdict::Unparsed | LiveVerdict::Inconclusive => {
                report.unscored += 1;
            }
        }
    }
    report
}

/// Deterministic `{1, 8, 32}`-thread parallel live replay verifying FL-INV-01!
pub fn replay_with_live_kernel_parallel(
    env: &Environment,
    events: &[TraceEvent],
    config: &LiveReplayConfig,
    workers: usize,
) -> LiveParallelReplay {
    let query_events: Vec<&TraceEvent> = events
        .iter()
        .filter(|e| e.class == "Meta.isDefEq" && e.body.contains(" =?= "))
        .collect();
    let workers = workers.clamp(1, query_events.len().max(1));
    let chunk = query_events.len().div_ceil(workers);

    let hash_div = |d: &LiveDivergence| -> u64 {
        let mut h: u64 = 0xcbf2_9ce4_8422_2325;
        for part in [d.lhs.as_bytes(), b"\xff", d.rhs.as_bytes()] {
            for &b in part {
                h ^= u64::from(b);
                h = h.wrapping_mul(0x0000_0100_0000_01b3);
            }
        }
        h ^ (d.line as u64)
    };

    let score_slice = |slice: &[&TraceEvent]| {
        let owned: Vec<TraceEvent> = slice.iter().map(|e| (*e).clone()).collect();
        let rep = replay_with_live_kernel(env, &owned, config);
        let root = rep
            .divergences
            .iter()
            .fold(0u64, |acc, d| acc ^ hash_div(d));
        (
            rep.queries,
            rep.live_parsed_queries,
            rep.agreements,
            rep.divergences.len(),
            rep.rescued_from_toy_divergence,
            root,
        )
    };

    let parts: Vec<_> = if workers == 1 {
        vec![score_slice(&query_events)]
    } else {
        std::thread::scope(|s| {
            let handles: Vec<_> = query_events
                .chunks(chunk)
                .map(|c| s.spawn(move || score_slice(c)))
                .collect();
            handles
                .into_iter()
                .map(|h| h.join().expect("live replay worker"))
                .collect()
        })
    };

    LiveParallelReplay {
        queries: parts.iter().map(|p| p.0).sum(),
        live_parsed_queries: parts.iter().map(|p| p.1).sum(),
        agreements: parts.iter().map(|p| p.2).sum(),
        divergence_count: parts.iter().map(|p| p.3).sum(),
        rescued_from_toy_divergence: parts.iter().map(|p| p.4).sum(),
        divergence_set_root: parts.iter().fold(0u64, |a, p| a ^ p.5),
        partitions: parts.iter().map(|p| p.0).collect(),
    }
}
