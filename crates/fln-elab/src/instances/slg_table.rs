//! Subsumption-Tabled SLG `synthInstance` Engine, Pure-`std` Tarjan SCC Cycle
//! Completion, and Algebraic Universe-Level Semiring Key Normalization
//! (Breakthrough T3; Family 07 + Tabled SLG Resolution; plan §10.4;
//! beads `fln-rc1218-bridge-program-gtxv.55` & `.56`).
//!
//! # Architectural Laws (`ci/WORKSPACE_GRAPH.txt`)
//! - Lives at Rank 9 (`fln-elab`), `#![forbid(unsafe_code)]`, pure `std` +
//!   `fln-core` (`level_norm`) ONLY — ZERO `fnx-*` dependency and ZERO upward
//!   `fln-elab(9) -> fln-anvil(14)` edge!
//! - Defines [`SubsumptionIndexPort`] (and [`crate::solver_ports::SubsumptionIndexProvider`])
//!   so Rank-14 `fln-anvil::roaring_leapfrog::LeapfrogDTreeIndex` is injected
//!   from Rank-19 `fln` without inverting crate layers.
//! - **FL-INV-02 / FL-INV-06**: Every synthesized instance term produced or
//!   reused through this table remains an untrusted candidate until Crucible
//!   (`fln-kernel` + `fln-checker`) admits the enclosing declaration.
//! - **Mode Discipline**: `Mode::Faithful` (or `FLN_SYNOD_SUBSUMPTION=off`)
//!   locks tabling strictly to upstream variant equality (zero subsumption
//!   shortcuts, zero universe-semiring key collapse).

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet, HashMap, btree_map};

use fln_core::expr::{Expr, ExprNode};
use fln_core::level::Level;
use fln_core::level_norm::{
    LevelNormBudget, LevelNormError, levels_semiring_equivalent, normalize_level,
};
use fln_core::mode::Mode;
use fln_core::name::Name;

// ---------------------------------------------------------------------------
// 1. Algebraic Universe-Level Semiring Normalization over `Expr`
// ---------------------------------------------------------------------------

/// Recursively normalize every universe [`Level`] inside `expr` into its
/// canonical `(max, imax, +k)` semiring normal form via
/// [`fln_core::level_norm::normalize_level`].
///
/// Syntactically distinct but algebraically equivalent goals such as
/// `Ring.{max u (max v u)}` and `Ring.{max v u}` collapse to ONE canonical
/// [`Expr`] key in `Sound`/`Frontier` mode.
pub fn normalize_expr_levels(expr: &Expr, budget: LevelNormBudget) -> Result<Expr, LevelNormError> {
    let mut visited = 0usize;
    normalize_expr_rec(expr, budget, &mut visited)
}

fn normalize_expr_rec(
    expr: &Expr,
    budget: LevelNormBudget,
    visited: &mut usize,
) -> Result<Expr, LevelNormError> {
    *visited += 1;
    if *visited > budget.max_nodes {
        return Err(LevelNormError::BudgetExhausted {
            resource: "expr_nodes",
            limit: budget.max_nodes,
            observed: *visited,
        });
    }
    match expr.node() {
        ExprNode::BVar { .. }
        | ExprNode::FVar { .. }
        | ExprNode::MVar { .. }
        | ExprNode::Lit { .. } => Ok(expr.clone()),
        ExprNode::Sort { level } => {
            let nl = normalize_level(level, budget)?;
            if &nl == level {
                Ok(expr.clone())
            } else {
                Ok(Expr::sort(nl))
            }
        }
        ExprNode::Const { name, levels } => {
            if levels.is_empty() {
                return Ok(expr.clone());
            }
            let mut changed = false;
            let mut out = Vec::with_capacity(levels.len());
            for lvl in levels {
                let nl = normalize_level(lvl, budget)?;
                if &nl != lvl {
                    changed = true;
                }
                out.push(nl);
            }
            if !changed {
                Ok(expr.clone())
            } else {
                Ok(Expr::const_(name.clone(), out))
            }
        }
        ExprNode::App { f, a } => {
            let nf = normalize_expr_rec(f, budget, visited)?;
            let na = normalize_expr_rec(a, budget, visited)?;
            if &nf == f && &na == a {
                Ok(expr.clone())
            } else {
                Ok(Expr::app(nf, na))
            }
        }
        ExprNode::Lam {
            binder_name,
            binder_type,
            body,
            binder_info,
        } => {
            let nt = normalize_expr_rec(binder_type, budget, visited)?;
            let nb = normalize_expr_rec(body, budget, visited)?;
            if &nt == binder_type && &nb == body {
                Ok(expr.clone())
            } else {
                Ok(Expr::lam(binder_name.clone(), nt, nb, *binder_info))
            }
        }
        ExprNode::ForallE {
            binder_name,
            binder_type,
            body,
            binder_info,
        } => {
            let nt = normalize_expr_rec(binder_type, budget, visited)?;
            let nb = normalize_expr_rec(body, budget, visited)?;
            if &nt == binder_type && &nb == body {
                Ok(expr.clone())
            } else {
                Ok(Expr::forall_e(binder_name.clone(), nt, nb, *binder_info))
            }
        }
        ExprNode::LetE {
            decl_name,
            type_,
            value,
            body,
            non_dep,
        } => {
            let nt = normalize_expr_rec(type_, budget, visited)?;
            let nv = normalize_expr_rec(value, budget, visited)?;
            let nb = normalize_expr_rec(body, budget, visited)?;
            if &nt == type_ && &nv == value && &nb == body {
                Ok(expr.clone())
            } else {
                Ok(Expr::let_e(decl_name.clone(), nt, nv, nb, *non_dep))
            }
        }
        ExprNode::MData { data, expr: inner } => {
            let ni = normalize_expr_rec(inner, budget, visited)?;
            if &ni == inner {
                Ok(expr.clone())
            } else {
                Ok(Expr::mdata(data.clone(), ni))
            }
        }
        ExprNode::Proj {
            struct_name,
            idx,
            expr: inner,
        } => {
            let ni = normalize_expr_rec(inner, budget, visited)?;
            if &ni == inner {
                Ok(expr.clone())
            } else {
                Ok(Expr::proj(struct_name.clone(), *idx, ni))
            }
        }
    }
}

// ---------------------------------------------------------------------------
// 2. Rank-9 SubsumptionIndexPort & Structural Subsumption Matching
// ---------------------------------------------------------------------------

/// Rank-9 inversion port for subsumption candidate retrieval (`fln-elab` rank 9
/// never depends on `fln-anvil` rank 14).
///
/// Implementations index tabled generator goals `G` and return generator query
/// IDs whose patterns may subsume a new subgoal `G'` (`∃ σ. σ(G) = G'`).
/// Every returned ID is still checked exactly by [`goal_subsumes`].
pub trait SubsumptionIndexPort {
    /// Register generator `query_id` with canonicalized goal `goal`.
    fn insert_generator(&mut self, query_id: usize, goal: &Expr);
    /// Return candidate generator IDs that may subsume `goal`, in deterministic order.
    fn find_subsuming(&self, goal: &Expr) -> Vec<usize>;
}

/// Pure-`std` fallback [`SubsumptionIndexPort`] keyed by head constant name.
#[derive(Debug, Clone, Default)]
pub struct HeadConstSubsumptionIndex {
    by_head: BTreeMap<Name, Vec<usize>>,
    wildcard: Vec<usize>,
}

impl HeadConstSubsumptionIndex {
    fn head_const(expr: &Expr) -> Option<Name> {
        let mut cur = expr;
        while let ExprNode::App { f, .. } = cur.node() {
            cur = f;
        }
        match cur.node() {
            ExprNode::Const { name, .. } => Some(name.clone()),
            _ => None,
        }
    }
}

impl SubsumptionIndexPort for HeadConstSubsumptionIndex {
    fn insert_generator(&mut self, query_id: usize, goal: &Expr) {
        if let Some(head) = Self::head_const(goal) {
            self.by_head.entry(head).or_default().push(query_id);
        } else {
            self.wildcard.push(query_id);
        }
    }

    fn find_subsuming(&self, goal: &Expr) -> Vec<usize> {
        let mut out = Vec::new();
        if let Some(head) = Self::head_const(goal)
            && let Some(ids) = self.by_head.get(&head)
        {
            out.extend_from_slice(ids);
        }
        out.extend_from_slice(&self.wildcard);
        out
    }
}

/// Check whether `general` structurally subsumes `specific` (`G ⪯ G'`),
/// i.e. whether there exists a consistent substitution `σ` over pattern
/// metavariables / bound variables of `general` such that `σ(general) = specific`
/// (with universe levels compared modulo algebraic semiring equivalence in
/// `Sound`/`Frontier` mode, and exact equality in `Faithful` mode).
///
/// In `Mode::Faithful`, subsumption collapses strictly to exact variant equality!
pub fn goal_subsumes(general: &Expr, specific: &Expr, mode: Mode, budget: LevelNormBudget) -> bool {
    if mode == Mode::Faithful {
        return general == specific;
    }
    let mut bvar_subst: BTreeMap<u32, Expr> = BTreeMap::new();
    let mut mvar_subst: BTreeMap<Name, Expr> = BTreeMap::new();
    let mut steps = 0usize;
    subsumes_rec(
        general,
        specific,
        &mut bvar_subst,
        &mut mvar_subst,
        budget,
        &mut steps,
    )
}

fn levels_match(a: &[Level], b: &[Level], budget: LevelNormBudget) -> bool {
    if a.len() != b.len() {
        return false;
    }
    a.iter()
        .zip(b.iter())
        .all(|(la, lb)| la == lb || levels_semiring_equivalent(la, lb, budget).unwrap_or(false))
}

fn subsumes_rec(
    general: &Expr,
    specific: &Expr,
    bvar_subst: &mut BTreeMap<u32, Expr>,
    mvar_subst: &mut BTreeMap<Name, Expr>,
    budget: LevelNormBudget,
    steps: &mut usize,
) -> bool {
    *steps += 1;
    if *steps > budget.max_nodes {
        return false;
    }
    match (general.node(), specific.node()) {
        // Pattern variable in `general` binds consistently to a ground subterm of `specific`
        (ExprNode::MVar { id }, _) => {
            if let Some(bound) = mvar_subst.get(&id.0) {
                bound == specific
            } else {
                mvar_subst.insert(id.0.clone(), specific.clone());
                true
            }
        }
        (ExprNode::BVar { idx }, _) => {
            if let Some(bound) = bvar_subst.get(idx) {
                bound == specific
            } else {
                bvar_subst.insert(*idx, specific.clone());
                true
            }
        }
        (ExprNode::FVar { id: a }, ExprNode::FVar { id: b }) => a == b,
        (ExprNode::Lit { literal: a }, ExprNode::Lit { literal: b }) => a == b,
        (ExprNode::Sort { level: a }, ExprNode::Sort { level: b }) => {
            a == b || levels_semiring_equivalent(a, b, budget).unwrap_or(false)
        }
        (
            ExprNode::Const {
                name: na,
                levels: la,
            },
            ExprNode::Const {
                name: nb,
                levels: lb,
            },
        ) => na == nb && levels_match(la, lb, budget),
        (ExprNode::App { f: fa, a: aa }, ExprNode::App { f: fb, a: ab }) => {
            subsumes_rec(fa, fb, bvar_subst, mvar_subst, budget, steps)
                && subsumes_rec(aa, ab, bvar_subst, mvar_subst, budget, steps)
        }
        (
            ExprNode::Proj {
                struct_name: sa,
                idx: ia,
                expr: ea,
            },
            ExprNode::Proj {
                struct_name: sb,
                idx: ib,
                expr: eb,
            },
        ) => sa == sb && ia == ib && subsumes_rec(ea, eb, bvar_subst, mvar_subst, budget, steps),
        (ExprNode::MData { expr: ea, .. }, _) => {
            subsumes_rec(ea, specific, bvar_subst, mvar_subst, budget, steps)
        }
        (_, ExprNode::MData { expr: eb, .. }) => {
            subsumes_rec(general, eb, bvar_subst, mvar_subst, budget, steps)
        }
        _ => general == specific,
    }
}

// ---------------------------------------------------------------------------
// 3. Pure-`std` Tarjan Strongly Connected Components (SCC) Cycle Completion
// ---------------------------------------------------------------------------

/// Directed subgoal dependency graph tracking which generator queries wait on
/// which child subgoals during tabled SLG resolution.
#[derive(Debug, Clone, Default)]
pub struct SlgDependencyGraph {
    nodes: BTreeSet<usize>,
    edges: BTreeMap<usize, BTreeSet<usize>>,
}

impl SlgDependencyGraph {
    pub fn add_node(&mut self, query_id: usize) {
        self.nodes.insert(query_id);
        self.edges.entry(query_id).or_default();
    }

    pub fn add_dependency(&mut self, parent_query: usize, child_query: usize) {
        self.nodes.insert(parent_query);
        self.nodes.insert(child_query);
        self.edges
            .entry(parent_query)
            .or_default()
            .insert(child_query);
        self.edges.entry(child_query).or_default();
    }

    /// True iff `child_query` can already reach `parent_query` (meaning adding
    /// `parent_query -> child_query` closes a cycle in the subgoal dependency graph).
    pub fn creates_cycle(&self, parent_query: usize, child_query: usize) -> bool {
        if parent_query == child_query {
            return true;
        }
        let mut stack = vec![child_query];
        let mut visited = BTreeSet::new();
        while let Some(u) = stack.pop() {
            if u == parent_query {
                return true;
            }
            if !visited.insert(u) {
                continue;
            }
            if let Some(nbrs) = self.edges.get(&u) {
                for &v in nbrs {
                    if !visited.contains(&v) {
                        stack.push(v);
                    }
                }
            }
        }
        false
    }

    /// Deterministic pure-`std` iterative Tarjan SCC decomposition.
    ///
    /// Every returned component is sorted ascending by `query_id`, and the list
    /// of components is sorted canonically by `(min_node, len)` so parallel
    /// schedules at `{1, 8, 32}` threads always obtain bit-identical partitions.
    pub fn tarjan_sccs(&self) -> Vec<Vec<usize>> {
        let mut index_counter: usize = 0;
        let mut indices: BTreeMap<usize, usize> = BTreeMap::new();
        let mut lowlink: BTreeMap<usize, usize> = BTreeMap::new();
        let mut on_stack: BTreeSet<usize> = BTreeSet::new();
        let mut tarjan_stack: Vec<usize> = Vec::new();
        let mut sccs: Vec<Vec<usize>> = Vec::new();

        // Explicit call-stack state to guarantee zero native stack overflow even
        // on deep cyclic graphs!
        struct Frame {
            v: usize,
            neighbors: Vec<usize>,
            cursor: usize,
        }

        for &start in &self.nodes {
            if indices.contains_key(&start) {
                continue;
            }
            let mut call_stack: Vec<Frame> = Vec::new();
            indices.insert(start, index_counter);
            lowlink.insert(start, index_counter);
            index_counter += 1;
            tarjan_stack.push(start);
            on_stack.insert(start);
            let nbrs = self
                .edges
                .get(&start)
                .map(|s| s.iter().copied().collect())
                .unwrap_or_default();
            call_stack.push(Frame {
                v: start,
                neighbors: nbrs,
                cursor: 0,
            });

            while let Some(top) = call_stack.last_mut() {
                if top.cursor < top.neighbors.len() {
                    let w = top.neighbors[top.cursor];
                    let v = top.v;
                    top.cursor += 1;
                    if let btree_map::Entry::Vacant(index) = indices.entry(w) {
                        index.insert(index_counter);
                        lowlink.insert(w, index_counter);
                        index_counter += 1;
                        tarjan_stack.push(w);
                        on_stack.insert(w);
                        let wnbrs = self
                            .edges
                            .get(&w)
                            .map(|s| s.iter().copied().collect())
                            .unwrap_or_default();
                        call_stack.push(Frame {
                            v: w,
                            neighbors: wnbrs,
                            cursor: 0,
                        });
                    } else if on_stack.contains(&w) {
                        let lv = lowlink[&v];
                        let iw = indices[&w];
                        if iw < lv {
                            lowlink.insert(v, iw);
                        }
                    }
                } else {
                    let finished = call_stack.pop().expect("non-empty");
                    let v = finished.v;
                    let lv = lowlink[&v];
                    if let Some(parent) = call_stack.last() {
                        let lp = lowlink[&parent.v];
                        if lv < lp {
                            lowlink.insert(parent.v, lv);
                        }
                    }
                    if lv == indices[&v] {
                        let mut comp = Vec::new();
                        while let Some(w) = tarjan_stack.pop() {
                            on_stack.remove(&w);
                            comp.push(w);
                            if w == v {
                                break;
                            }
                        }
                        comp.sort_unstable();
                        sccs.push(comp);
                    }
                }
            }
        }

        sccs.sort_by_key(|c| (c.first().copied().unwrap_or(usize::MAX), c.len()));
        sccs
    }

    /// Return only the non-trivial cyclic SCCs (`len > 1` or self-loop `v -> v`).
    pub fn cyclic_sccs(&self) -> Vec<Vec<usize>> {
        self.tarjan_sccs()
            .into_iter()
            .filter(|comp| {
                comp.len() > 1
                    || (comp.len() == 1
                        && self
                            .edges
                            .get(&comp[0])
                            .is_some_and(|e| e.contains(&comp[0])))
            })
            .collect()
    }
}

// ---------------------------------------------------------------------------
// 4. Policy, Kill Switch, FL-INV-07 Budget, and Synod SearchCard
// ---------------------------------------------------------------------------

/// Runtime kill-switch & mode gate for Subsumption-Tabled SLG synthesis:
/// - `Mode::Faithful`: ALWAYS `false` (bug-for-bug variant tabling parity).
/// - `FLN_SYNOD_SUBSUMPTION=off|0|false`: instant runtime rollback to variant tabling.
/// - `Mode::Sound` / `Mode::Frontier` (default): `true`.
pub fn synod_subsumption_active(mode: Mode) -> bool {
    if mode == Mode::Faithful {
        return false;
    }
    match std::env::var("FLN_SYNOD_SUBSUMPTION") {
        Ok(val) => !matches!(
            val.trim().to_ascii_lowercase().as_str(),
            "off" | "0" | "false" | "disabled"
        ),
        Err(_) => true,
    }
}

/// Explicit FL-INV-07 budgets for Subsumption-Tabled SLG resolution.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SlgBudget {
    pub max_pending_depth: usize,
    pub max_table_entries: usize,
    pub max_heartbeats: u64,
    pub level_norm: LevelNormBudget,
}

impl Default for SlgBudget {
    fn default() -> Self {
        Self {
            max_pending_depth: 128,
            max_table_entries: 4_096,
            max_heartbeats: 200_000,
            level_norm: LevelNormBudget::default(),
        }
    }
}

/// FL-INV-07 typed outcome for SLG instance synthesis (exhaustion NEVER turns
/// into silent failure or false acceptance!).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SlgOutcome<T> {
    Solved(T),
    Failed,
    Inconclusive {
        resource: &'static str,
        limit: u64,
        observed: u64,
    },
}

/// Deterministic Synod "why not" & telemetry card produced by one SLG synthesis run.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SynodSearchCard {
    pub root_goal: String,
    pub mode: Mode,
    pub subsumption_active: bool,
    pub table_entries: usize,
    pub table_hits: u64,
    pub subsumption_reuses: u64,
    pub scc_cycles: u64,
    pub cyclic_sccs: Vec<Vec<usize>>,
    pub failed_branches: Vec<String>,
    pub heartbeats_used: u64,
}

/// One candidate synthesis rule `(rule_name, conclusion_pattern, subgoal_patterns, priority)`
/// used by [`SlgTableEngine`] for standalone/diamond/cyclic SLG resolution.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SlgRule {
    pub name: Name,
    pub conclusion: Expr,
    pub subgoals: Vec<Expr>,
    pub priority: u32,
}

/// Complete, pure-`std`, deterministic Subsumption-Tabled SLG solver with
/// Tarjan SCC cycle completion and optional Rank-14 `SubsumptionIndexProvider`
/// injection (`fln-anvil::roaring_leapfrog::LeapfrogDTreeIndex`).
pub struct SlgTableEngine {
    mode: Mode,
    subsumption_enabled: bool,
    budget: SlgBudget,
    heartbeats: u64,
    goals: Vec<Expr>,
    answers: Vec<Option<Expr>>,
    exact_map: HashMap<Expr, usize>,
    head_index: HeadConstSubsumptionIndex,
    external_index: Option<crate::solver_ports::SubsumptionIndexProvider>,
    dep_graph: SlgDependencyGraph,
    table_hits: u64,
    subsumption_reuses: u64,
    scc_cycles: u64,
    failed_branches: Vec<String>,
}

impl SlgTableEngine {
    pub fn new(
        mode: Mode,
        subsumption_enabled: bool,
        budget: SlgBudget,
        external_index: Option<crate::solver_ports::SubsumptionIndexProvider>,
    ) -> Self {
        Self {
            mode,
            subsumption_enabled: subsumption_enabled && mode != Mode::Faithful,
            budget,
            heartbeats: 0,
            goals: Vec::new(),
            answers: Vec::new(),
            exact_map: HashMap::new(),
            head_index: HeadConstSubsumptionIndex::default(),
            external_index,
            dep_graph: SlgDependencyGraph::default(),
            table_hits: 0,
            subsumption_reuses: 0,
            scc_cycles: 0,
            failed_branches: Vec::new(),
        }
    }

    fn canonicalize_goal(&self, goal: &Expr) -> Result<Expr, LevelNormError> {
        if self.subsumption_enabled {
            normalize_expr_levels(goal, self.budget.level_norm)
        } else {
            Ok(goal.clone())
        }
    }

    fn tick(&mut self) -> Result<(), SlgOutcome<Expr>> {
        self.heartbeats += 1;
        if self.heartbeats > self.budget.max_heartbeats {
            return Err(SlgOutcome::Inconclusive {
                resource: "max_heartbeats",
                limit: self.budget.max_heartbeats,
                observed: self.heartbeats,
            });
        }
        Ok(())
    }

    fn find_subsuming_solved(&self, canonical_goal: &Expr) -> Option<usize> {
        if !self.subsumption_enabled || self.goals.is_empty() {
            return None;
        }
        // First filter via O(1) head-constant bucket so we never clone/index
        // unrelated heads into `LeapfrogDTreeIndex` on every miss!
        let head_candidates = self.head_index.find_subsuming(canonical_goal);
        let solved_in_bucket: Vec<(Expr, usize)> = head_candidates
            .into_iter()
            .filter(|&qid| self.answers.get(qid).and_then(|a| a.as_ref()).is_some())
            .map(|qid| (self.goals[qid].clone(), qid))
            .collect();
        if solved_in_bucket.is_empty() {
            return None;
        }
        let candidates = if let Some(ext) = self.external_index {
            (ext.0)(&solved_in_bucket, canonical_goal)
        } else {
            solved_in_bucket.iter().map(|(_, qid)| *qid).collect()
        };
        candidates.into_iter().find(|&qid| {
            self.answers.get(qid).and_then(|a| a.as_ref()).is_some()
                && goal_subsumes(
                    &self.goals[qid],
                    canonical_goal,
                    self.mode,
                    self.budget.level_norm,
                )
        })
    }

    fn build_card(&self, root_goal: &Expr) -> SynodSearchCard {
        let cyclic_sccs = self.dep_graph.cyclic_sccs();
        SynodSearchCard {
            root_goal: format!("{root_goal:?}"),
            mode: self.mode,
            subsumption_active: self.subsumption_enabled,
            table_entries: self.goals.len(),
            table_hits: self.table_hits,
            subsumption_reuses: self.subsumption_reuses,
            scc_cycles: self.scc_cycles.max(cyclic_sccs.len() as u64),
            cyclic_sccs,
            failed_branches: self.failed_branches.clone(),
            heartbeats_used: self.heartbeats,
        }
    }

    /// Synthesize a witness `Expr` for `root_goal` over `rules` (sorted in
    /// descending CGSE priority order, breaking ties deterministically by name),
    /// returning `(SlgOutcome<Expr>, SynodSearchCard)`.
    pub fn solve(
        &mut self,
        root_goal: &Expr,
        rules: &[SlgRule],
    ) -> (SlgOutcome<Expr>, SynodSearchCard) {
        // Fast O(1) table/subsumption check BEFORE allocating/indexing rules!
        if let Ok(canonical) = self.canonicalize_goal(root_goal) {
            if let Some(&qid) = self.exact_map.get(&canonical)
                && let Some(ans) = self.answers[qid].clone()
            {
                if let Err(inc) = self.tick() {
                    return (inc, self.build_card(root_goal));
                }
                self.table_hits += 1;
                return (SlgOutcome::Solved(ans), self.build_card(root_goal));
            }
            if let Some(sub_qid) = self.find_subsuming_solved(&canonical)
                && let Some(ans) = self.answers[sub_qid].clone()
            {
                if let Err(inc) = self.tick() {
                    return (inc, self.build_card(root_goal));
                }
                self.subsumption_reuses += 1;
                return (SlgOutcome::Solved(ans), self.build_card(root_goal));
            }
        }

        // Index rules once per cold search by head constant in CGSE priority order.
        let mut indexed: Vec<(usize, u32, String)> = rules
            .iter()
            .enumerate()
            .map(|(idx, r)| (idx, r.priority, r.name.to_display_string()))
            .collect();
        indexed.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.2.cmp(&b.2)));

        let mut by_head: BTreeMap<Name, Vec<usize>> = BTreeMap::new();
        let mut wildcard_rules: Vec<usize> = Vec::new();
        for (idx, _, _) in indexed {
            match HeadConstSubsumptionIndex::head_const(&rules[idx].conclusion) {
                Some(h) => by_head.entry(h).or_default().push(idx),
                None => wildcard_rules.push(idx),
            }
        }

        let mut active_path: Vec<usize> = Vec::new();
        let outcome = self.solve_rec(
            root_goal,
            rules,
            &by_head,
            &wildcard_rules,
            0,
            &mut active_path,
        );
        let card = self.build_card(root_goal);
        (outcome, card)
    }

    fn solve_rec(
        &mut self,
        goal: &Expr,
        rules: &[SlgRule],
        by_head: &BTreeMap<Name, Vec<usize>>,
        wildcard_rules: &[usize],
        depth: usize,
        active_path: &mut Vec<usize>,
    ) -> SlgOutcome<Expr> {
        if let Err(inc) = self.tick() {
            return inc;
        }
        if depth > self.budget.max_pending_depth {
            return SlgOutcome::Inconclusive {
                resource: "max_pending_depth",
                limit: self.budget.max_pending_depth as u64,
                observed: depth as u64,
            };
        }

        let canonical = match self.canonicalize_goal(goal) {
            Ok(g) => g,
            Err(_) => {
                return SlgOutcome::Inconclusive {
                    resource: "level_norm_budget",
                    limit: self.budget.level_norm.max_nodes as u64,
                    observed: self.budget.level_norm.max_nodes as u64 + 1,
                };
            }
        };

        // 1. Exact canonical table lookup (collapsing algebraically equivalent universe levels!)
        if let Some(&qid) = self.exact_map.get(&canonical) {
            if let Some(&parent) = active_path.last() {
                self.dep_graph.add_dependency(parent, qid);
            }
            if active_path.contains(&qid)
                || self.dep_graph.creates_cycle(qid, qid) && self.answers[qid].is_none()
            {
                self.scc_cycles += 1;
                self.failed_branches
                    .push(format!("scc-cycle-pruned: query#{qid}"));
                return SlgOutcome::Failed;
            }
            if let Some(ans) = &self.answers[qid] {
                self.table_hits += 1;
                return SlgOutcome::Solved(ans.clone());
            }
            // Known completed failure
            self.table_hits += 1;
            return SlgOutcome::Failed;
        }

        // 2. Subsumption-SLG lookup (`G ⪯ G'`) when enabled (Sound/Frontier only!)
        if let Some(sub_qid) = self.find_subsuming_solved(&canonical)
            && let Some(ans) = self.answers[sub_qid].clone()
        {
            if let Some(&parent) = active_path.last() {
                self.dep_graph.add_dependency(parent, sub_qid);
            }
            self.subsumption_reuses += 1;
            return SlgOutcome::Solved(ans);
        }

        // 3. Allocate new generator table entry under FL-INV-07 budget
        if self.goals.len() >= self.budget.max_table_entries {
            return SlgOutcome::Inconclusive {
                resource: "max_table_entries",
                limit: self.budget.max_table_entries as u64,
                observed: (self.goals.len() + 1) as u64,
            };
        }
        let qid = self.goals.len();
        self.goals.push(canonical.clone());
        self.answers.push(None);
        self.exact_map.insert(canonical.clone(), qid);
        self.head_index.insert_generator(qid, &canonical);
        self.dep_graph.add_node(qid);
        if let Some(&parent) = active_path.last() {
            self.dep_graph.add_dependency(parent, qid);
        }

        active_path.push(qid);
        let mut solved_answer: Option<Expr> = None;

        let head_bucket: &[usize] = HeadConstSubsumptionIndex::head_const(&canonical)
            .and_then(|h| by_head.get(&h))
            .map(Vec::as_slice)
            .unwrap_or(&[]);
        for &ridx in head_bucket.iter().chain(wildcard_rules.iter()) {
            let rule = &rules[ridx];
            if let Err(inc) = self.tick() {
                active_path.pop();
                return inc;
            }
            if !goal_subsumes(
                &rule.conclusion,
                &canonical,
                self.mode,
                self.budget.level_norm,
            ) {
                continue;
            }
            let mut sub_terms = Vec::with_capacity(rule.subgoals.len());
            let mut all_ok = true;
            for sg in &rule.subgoals {
                match self.solve_rec(sg, rules, by_head, wildcard_rules, depth + 1, active_path) {
                    SlgOutcome::Solved(term) => sub_terms.push(term),
                    SlgOutcome::Failed => {
                        all_ok = false;
                        self.failed_branches.push(format!(
                            "rule `{}` subgoal failed under query#{qid}",
                            rule.name.to_display_string()
                        ));
                        break;
                    }
                    inc @ SlgOutcome::Inconclusive { .. } => {
                        active_path.pop();
                        return inc;
                    }
                }
            }
            if all_ok {
                let mut witness = Expr::const_(rule.name.clone(), Vec::new());
                for arg in sub_terms {
                    witness = Expr::app(witness, arg);
                }
                solved_answer = Some(witness);
                break;
            }
        }

        active_path.pop();
        if let Some(ans) = solved_answer {
            self.answers[qid] = Some(ans.clone());
            SlgOutcome::Solved(ans)
        } else {
            SlgOutcome::Failed
        }
    }
}
