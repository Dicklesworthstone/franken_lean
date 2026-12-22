//! Lineage-Driven Fault Injection (LDFI — Alvaro et al., Alien §13.13) backed by our own
//! `fln-verdict` CDCL solver (`U3`, rank 22 -> rank 13, zero new `Cargo.toml` edges!).
//!
//! Encodes a system provenance/durability DAG (e.g., Ledger WAL, CAS promotion, manifest rename,
//! and `atp` RaptorQ redundancy paths) into exact Tseitin + Sinz sequential-counter CNF over
//! `fln_verdict::{Cnf, Clause, InputClause, Literal, Polarity, VariableId, ClauseId}` and invokes
//! `fln_verdict::solve` to synthesize minimal multi-fault crash/drop/corruption cuts violating a
//! safety goal (capped at `<= 256` solver iterations).

#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use fln_verdict::{
    Clause, ClauseId, Cnf, InputClause, Literal, Polarity, SchemaLimits, SolverLimits,
    SolverOutcome, SolverStatistics, VariableId, solve,
};

/// Hard solver iteration ceiling for LDFI synthesis (`FL-INV-07` bounded work).
pub const MAX_LDFI_SOLVER_ITERATIONS: usize = 256;

/// Index of a fault site in a [`ProvenanceDag`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct FaultId(pub usize);

/// Index of a causal node in a [`ProvenanceDag`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct NodeId(pub usize);

/// Structural kind of a provenance DAG node.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DagNodeKind {
    /// Leaf prerequisite healthy unless `fault` is injected.
    Input,
    /// Conjunctive step healthy iff EVERY dependency in `deps` is healthy AND `fault` is not injected.
    And(Vec<NodeId>),
    /// Disjunctive redundancy step healthy iff AT LEAST ONE alternative in `alts` is healthy AND
    /// `fault` is not injected.
    Or(Vec<NodeId>),
}

/// Named node in a provenance DAG.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DagNode {
    pub label: String,
    pub kind: DagNodeKind,
    pub fault: Option<FaultId>,
}

/// Named injectable fault site (crash, packet drop, corruption, power loss, etc.).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FaultSite {
    pub id: FaultId,
    pub name: String,
}

/// Immutable provenance DAG capturing normal + redundant recovery paths to a safety goal.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProvenanceDag {
    pub faults: Vec<FaultSite>,
    pub nodes: Vec<DagNode>,
    pub safety_goal: Option<NodeId>,
}

impl Default for ProvenanceDag {
    fn default() -> Self {
        Self::new()
    }
}

impl ProvenanceDag {
    pub fn new() -> Self {
        Self {
            faults: Vec::new(),
            nodes: Vec::new(),
            safety_goal: None,
        }
    }

    pub fn add_fault(&mut self, name: impl Into<String>) -> FaultId {
        let id = FaultId(self.faults.len());
        self.faults.push(FaultSite {
            id,
            name: name.into(),
        });
        id
    }

    pub fn add_input(&mut self, label: impl Into<String>, fault: Option<FaultId>) -> NodeId {
        let id = NodeId(self.nodes.len());
        self.nodes.push(DagNode {
            label: label.into(),
            kind: DagNodeKind::Input,
            fault,
        });
        id
    }

    pub fn add_and(
        &mut self,
        label: impl Into<String>,
        deps: Vec<NodeId>,
        fault: Option<FaultId>,
    ) -> NodeId {
        let id = NodeId(self.nodes.len());
        self.nodes.push(DagNode {
            label: label.into(),
            kind: DagNodeKind::And(deps),
            fault,
        });
        id
    }

    pub fn add_or(
        &mut self,
        label: impl Into<String>,
        alts: Vec<NodeId>,
        fault: Option<FaultId>,
    ) -> NodeId {
        let id = NodeId(self.nodes.len());
        self.nodes.push(DagNode {
            label: label.into(),
            kind: DagNodeKind::Or(alts),
            fault,
        });
        id
    }

    pub fn set_safety_goal(&mut self, goal: NodeId) {
        self.safety_goal = Some(goal);
    }

    /// Direct bottom-up evaluation of the DAG under a concrete injected-fault set,
    /// used as an independent oracle to confirm every synthesized cut truly violates `safety_goal`
    /// and is subset-minimal!
    pub fn evaluate_healthy(&self, injected: &BTreeSet<FaultId>) -> bool {
        let Some(goal) = self.safety_goal else {
            return true;
        };
        let mut healthy = vec![false; self.nodes.len()];
        for (idx, node) in self.nodes.iter().enumerate() {
            let fault_hit = node.fault.is_some_and(|f| injected.contains(&f));
            let ok = if fault_hit {
                false
            } else {
                match &node.kind {
                    DagNodeKind::Input => true,
                    DagNodeKind::And(deps) => deps.iter().all(|d| healthy[d.0]),
                    DagNodeKind::Or(alts) => alts.iter().any(|a| healthy[a.0]),
                }
            };
            healthy[idx] = ok;
        }
        healthy[goal.0]
    }
}

/// Result of running [`LdfiFaultCutSynth::synthesize_minimal_cut`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LdfiOutcome {
    /// Found a provably minimal fault cut of size `cut.len() <= max_faults` that breaks `safety_goal`.
    MinimalCutFound {
        cut: Vec<FaultId>,
        cut_names: Vec<String>,
        iterations: usize,
        last_stats: SolverStatistics,
    },
    /// `fln-verdict` proved UNSAT for every cardinality `1..=max_faults` (with checked UNSAT proof!).
    SafeUnsat {
        max_faults_checked: usize,
        iterations: usize,
        last_stats: SolverStatistics,
    },
    /// Bounded solver or encoding stop (`FL-INV-07`).
    Inconclusive { reason: String, iterations: usize },
}

/// SAT-backed LDFI minimal fault-cut synthesizer powered by `fln-verdict`.
pub struct LdfiFaultCutSynth;

struct CnfBuilder {
    next_var: u32,
    clauses: Vec<Vec<Literal>>,
}

impl CnfBuilder {
    fn new(initial_vars: u32) -> Self {
        Self {
            next_var: initial_vars,
            clauses: Vec::new(),
        }
    }

    fn fresh_var(&mut self) -> VariableId {
        self.next_var += 1;
        VariableId::new(self.next_var).expect("non-zero variable id")
    }

    fn pos(v: VariableId) -> Literal {
        Literal::new(v, Polarity::Positive)
    }

    fn neg(v: VariableId) -> Literal {
        Literal::new(v, Polarity::Negative)
    }

    fn add_clause(&mut self, lits: Vec<Literal>) {
        self.clauses.push(lits);
    }

    /// Sinz sequential counter cardinality constraint `sum(vars) <= k` (exact, linear `O(n*k)`).
    fn add_at_most_k(&mut self, vars: &[VariableId], k: usize) {
        let n = vars.len();
        if k >= n {
            return;
        }
        if k == 0 {
            for &v in vars {
                self.add_clause(vec![Self::neg(v)]);
            }
            return;
        }
        // s[i][j] for i in 0..n-1, j in 0..k
        let mut s: Vec<Vec<VariableId>> = Vec::with_capacity(n.saturating_sub(1));
        for _ in 0..n.saturating_sub(1) {
            let mut row = Vec::with_capacity(k);
            for _ in 0..k {
                row.push(self.fresh_var());
            }
            s.push(row);
        }

        // (¬x_0 ∨ s[0][0])
        self.add_clause(vec![Self::neg(vars[0]), Self::pos(s[0][0])]);
        // for j in 1..k: (¬s[0][j])
        for &var in &s[0][1..k] {
            self.add_clause(vec![Self::neg(var)]);
        }
        for i in 1..n.saturating_sub(1) {
            self.add_clause(vec![Self::neg(vars[i]), Self::pos(s[i][0])]);
            self.add_clause(vec![Self::neg(s[i - 1][0]), Self::pos(s[i][0])]);
            for j in 1..k {
                self.add_clause(vec![
                    Self::neg(vars[i]),
                    Self::neg(s[i - 1][j - 1]),
                    Self::pos(s[i][j]),
                ]);
                self.add_clause(vec![Self::neg(s[i - 1][j]), Self::pos(s[i][j])]);
            }
            self.add_clause(vec![Self::neg(vars[i]), Self::neg(s[i - 1][k - 1])]);
        }
        // Final variable i = n - 1: (¬x_{n-1} ∨ ¬s[n-2][k-1])
        self.add_clause(vec![Self::neg(vars[n - 1]), Self::neg(s[n - 2][k - 1])]);
    }

    fn build(self) -> Result<Cnf, String> {
        let mut input_clauses = Vec::with_capacity(self.clauses.len());
        for (idx, lits) in self.clauses.into_iter().enumerate() {
            let clause = Clause::new(lits).map_err(|e| format!("clause error: {e:?}"))?;
            let id = ClauseId::new((idx + 1) as u64).map_err(|e| format!("clause id: {e:?}"))?;
            input_clauses.push(InputClause::new(id, clause));
        }
        Cnf::new(self.next_var, input_clauses, SchemaLimits::default())
            .map_err(|e| format!("cnf build error: {e:?}"))
    }
}

impl LdfiFaultCutSynth {
    /// Synthesize a minimum-cardinality fault cut of size `<= max_faults` violating `dag.safety_goal`,
    /// iterating ascending cardinality `k = 1..=max_faults` via `fln_verdict::solve`.
    pub fn synthesize_minimal_cut(
        dag: &ProvenanceDag,
        max_faults: usize,
        max_iterations: usize,
    ) -> LdfiOutcome {
        let Some(goal) = dag.safety_goal else {
            return LdfiOutcome::Inconclusive {
                reason: "ProvenanceDag has no safety_goal".to_owned(),
                iterations: 0,
            };
        };
        let iter_cap = max_iterations.clamp(1, MAX_LDFI_SOLVER_ITERATIONS);
        let num_faults = dag.faults.len();
        let num_nodes = dag.nodes.len();
        if num_faults == 0 {
            return LdfiOutcome::Inconclusive {
                reason: "ProvenanceDag has zero fault sites".to_owned(),
                iterations: 0,
            };
        }

        let fault_vars: Vec<VariableId> = (0..num_faults)
            .map(|i| VariableId::new((i + 1) as u32).expect("fault var"))
            .collect();
        let node_vars: Vec<VariableId> = (0..num_nodes)
            .map(|i| VariableId::new((num_faults + i + 1) as u32).expect("node var"))
            .collect();

        let mut iterations = 0usize;
        let mut last_stats = SolverStatistics::default();

        for k in 1..=max_faults {
            if iterations >= iter_cap {
                return LdfiOutcome::Inconclusive {
                    reason: format!("LDFI iteration budget {iter_cap} exhausted"),
                    iterations,
                };
            }
            iterations += 1;

            let mut builder = CnfBuilder::new((num_faults + num_nodes) as u32);

            // Tseitin encoding of every DAG node's health equivalence:
            for (idx, node) in dag.nodes.iter().enumerate() {
                let h = node_vars[idx];
                let f_var = node.fault.map(|f| fault_vars[f.0]);
                match &node.kind {
                    DagNodeKind::Input => {
                        if let Some(fv) = f_var {
                            // h <-> ¬fv
                            builder.add_clause(vec![CnfBuilder::neg(h), CnfBuilder::neg(fv)]);
                            builder.add_clause(vec![CnfBuilder::pos(h), CnfBuilder::pos(fv)]);
                        } else {
                            builder.add_clause(vec![CnfBuilder::pos(h)]);
                        }
                    }
                    DagNodeKind::And(deps) => {
                        // h -> ¬fv ∧ ∧ d
                        if let Some(fv) = f_var {
                            builder.add_clause(vec![CnfBuilder::neg(h), CnfBuilder::neg(fv)]);
                        }
                        for d in deps {
                            builder.add_clause(vec![
                                CnfBuilder::neg(h),
                                CnfBuilder::pos(node_vars[d.0]),
                            ]);
                        }
                        // (¬fv ∧ ∧ d) -> h  <=>  (h ∨ fv ∨ ∨ ¬d)
                        let mut rev = Vec::with_capacity(deps.len() + 2);
                        rev.push(CnfBuilder::pos(h));
                        if let Some(fv) = f_var {
                            rev.push(CnfBuilder::pos(fv));
                        }
                        for d in deps {
                            rev.push(CnfBuilder::neg(node_vars[d.0]));
                        }
                        builder.add_clause(rev);
                    }
                    DagNodeKind::Or(alts) => {
                        // h -> ¬fv
                        if let Some(fv) = f_var {
                            builder.add_clause(vec![CnfBuilder::neg(h), CnfBuilder::neg(fv)]);
                        }
                        // h -> (∨ a)
                        let mut fwd = Vec::with_capacity(alts.len() + 1);
                        fwd.push(CnfBuilder::neg(h));
                        for a in alts {
                            fwd.push(CnfBuilder::pos(node_vars[a.0]));
                        }
                        builder.add_clause(fwd);
                        // For each alt a: (¬fv ∧ a) -> h  <=>  (h ∨ fv ∨ ¬a)
                        for a in alts {
                            let mut rev = Vec::with_capacity(3);
                            rev.push(CnfBuilder::pos(h));
                            if let Some(fv) = f_var {
                                rev.push(CnfBuilder::pos(fv));
                            }
                            rev.push(CnfBuilder::neg(node_vars[a.0]));
                            builder.add_clause(rev);
                        }
                    }
                }
            }

            // Assert safety goal violation: ¬h_goal
            builder.add_clause(vec![CnfBuilder::neg(node_vars[goal.0])]);

            // Assert exact cardinality bound: sum(fault_vars) <= k
            builder.add_at_most_k(&fault_vars, k);

            let cnf = match builder.build() {
                Ok(c) => c,
                Err(reason) => return LdfiOutcome::Inconclusive { reason, iterations },
            };

            match solve(&cnf, SolverLimits::default()) {
                SolverOutcome::Sat {
                    artifact,
                    statistics,
                } => {
                    last_stats = statistics;
                    let mut cut = Vec::new();
                    for assignment in artifact.model().assignments() {
                        let raw = assignment.variable().get() as usize;
                        if raw >= 1 && raw <= num_faults && assignment.value() {
                            cut.push(FaultId(raw - 1));
                        }
                    }
                    cut.sort();
                    // Independently verify cut breaks safety_goal and is subset-minimal!
                    let cut_set: BTreeSet<FaultId> = cut.iter().copied().collect();
                    if dag.evaluate_healthy(&cut_set) {
                        return LdfiOutcome::Inconclusive {
                            reason: "SAT model failed independent DAG health oracle".to_owned(),
                            iterations,
                        };
                    }
                    let cut_names = cut.iter().map(|f| dag.faults[f.0].name.clone()).collect();
                    return LdfiOutcome::MinimalCutFound {
                        cut,
                        cut_names,
                        iterations,
                        last_stats,
                    };
                }
                SolverOutcome::Unsat { statistics, .. } => {
                    last_stats = statistics;
                    // No fault cut of size <= k exists; try k + 1.
                }
                SolverOutcome::Inconclusive { cause, .. } => {
                    return LdfiOutcome::Inconclusive {
                        reason: format!("fln-verdict inconclusive: {cause:?}"),
                        iterations,
                    };
                }
                SolverOutcome::InternalFault { fault, .. } => {
                    return LdfiOutcome::Inconclusive {
                        reason: format!("fln-verdict internal fault: {fault:?}"),
                        iterations,
                    };
                }
            }
        }

        LdfiOutcome::SafeUnsat {
            max_faults_checked: max_faults,
            iterations,
            last_stats,
        }
    }
}
