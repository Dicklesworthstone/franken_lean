//! §15.1, §15.3, §15.3c — Causal Proof Graph DAG with **type-system-enforced
//! Welding Law**, impact cones, minimal semantic blame slices, `fln why-trusts`
//! trust cones, and strictly advisory fragility signals.
//!
//! **THE WELDING LAW (Plan §15.1, FL-INV-05):**
//! Only [`CompletenessClass::Complete`] and [`CompletenessClass::Conservative`]
//! edges may drive Ledger invalidation or any trust decision. `Observed`,
//! `Opaque`, and `Inferred` edges may rank, explain, and suggest — NEVER
//! invalidate or enter a trust cone.
//!
//! This law is enforced **structurally** by [`AuthoritativeEdge`] and
//! [`AuthoritativeGraphView`]: no non-authoritative edge can even construct an
//! [`AuthoritativeEdge`], and both `compute_impact_cone` and
//! `compute_trust_cone` live exclusively on [`AuthoritativeGraphView`].

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use fln_core::name::Name;

use crate::journal::{
    EdgeMetadata, JournalEvent, JournalEventPayload, TraceError, TraceInconclusive, TraceLimits,
};
use crate::{
    CompletenessClass, EdgeFamily, FragilitySignal, ImpactCone, ImpactConeKind, ProofGraphEdge,
    ProofGraphNode, ProofGraphNodeKind, SemanticBlameSlice, TraceId, TrustCone, TrustConeEntry,
};

/// Completeness classes permitted by the Welding Law to drive invalidation or
/// trust decisions (§15.1).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum AuthoritativeCompleteness {
    Complete,
    Conservative,
}

impl AuthoritativeCompleteness {
    /// Narrow a general [`CompletenessClass`] into an authoritative class,
    /// returning `None` for `Observed`, `Opaque`, and `Inferred`.
    pub const fn try_from_completeness(c: CompletenessClass) -> Option<Self> {
        match c {
            CompletenessClass::Complete => Some(Self::Complete),
            CompletenessClass::Conservative => Some(Self::Conservative),
            CompletenessClass::Observed
            | CompletenessClass::Opaque
            | CompletenessClass::Inferred => None,
        }
    }

    pub const fn as_completeness(self) -> CompletenessClass {
        match self {
            Self::Complete => CompletenessClass::Complete,
            Self::Conservative => CompletenessClass::Conservative,
        }
    }
}

/// Sealed authoritative edge carrying ONLY `Complete` or `Conservative`
/// completeness (Welding Law structural invariant).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AuthoritativeEdge {
    from: TraceId,
    to: TraceId,
    family: EdgeFamily,
    completeness: AuthoritativeCompleteness,
    meta: EdgeMetadata,
}

impl AuthoritativeEdge {
    /// Attempt to admit a raw [`ProofGraphEdge`] into the authoritative edge set.
    /// Structurally rejects `Observed`, `Opaque`, and `Inferred` edges (`None`).
    pub fn try_new(edge: &ProofGraphEdge, meta: EdgeMetadata) -> Option<Self> {
        let completeness = AuthoritativeCompleteness::try_from_completeness(edge.completeness)?;
        Some(Self {
            from: edge.from,
            to: edge.to,
            family: edge.family,
            completeness,
            meta,
        })
    }

    pub const fn from(&self) -> TraceId {
        self.from
    }

    pub const fn to(&self) -> TraceId {
        self.to
    }

    pub const fn family(&self) -> EdgeFamily {
        self.family
    }

    pub const fn completeness(&self) -> AuthoritativeCompleteness {
        self.completeness
    }

    pub fn metadata(&self) -> &EdgeMetadata {
        &self.meta
    }
}

/// One stored edge inside [`CausalProofGraph`] with its full §15.1 metadata.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RichGraphEdge {
    pub edge: ProofGraphEdge,
    pub meta: EdgeMetadata,
}

/// Explicit conservative potential cone that traverses `Opaque` barriers and
/// reports every opaque barrier encountered (distinct from authoritative cones).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ConservativePotentialCone {
    pub root: TraceId,
    pub affected: Vec<Name>,
    pub opaque_barriers: Vec<TraceId>,
}

/// Deterministic in-memory Causal Proof Graph (Bet B7, Plan §15.1).
///
/// Edge direction convention:
/// * `from` = causal source / upstream dependency / premise / edit;
/// * `to`   = causal effect / downstream dependent / conclusion / affected node.
#[derive(Debug, Clone, Default)]
pub struct CausalProofGraph {
    nodes: BTreeMap<TraceId, ProofGraphNode>,
    edges: Vec<RichGraphEdge>,
    outgoing: BTreeMap<TraceId, Vec<usize>>,
    incoming: BTreeMap<TraceId, Vec<usize>>,
    decl_nodes: BTreeMap<Name, TraceId>,
}

impl CausalProofGraph {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn node_count(&self) -> usize {
        self.nodes.len()
    }

    pub fn edge_count(&self) -> usize {
        self.edges.len()
    }

    pub fn node(&self, id: TraceId) -> Option<&ProofGraphNode> {
        self.nodes.get(&id)
    }

    pub fn declaration_node(&self, name: &Name) -> Option<TraceId> {
        self.decl_nodes.get(name).copied()
    }

    pub fn add_node(&mut self, node: ProofGraphNode) {
        if let Some(prev) = self.nodes.get(&node.id)
            && let ProofGraphNodeKind::Declaration { name: ref old_name } = prev.kind
            && self.decl_nodes.get(old_name) == Some(&node.id)
        {
            self.decl_nodes.remove(old_name);
        }
        if let ProofGraphNodeKind::Declaration { ref name } = node.kind {
            self.decl_nodes.insert(name.clone(), node.id);
        }
        self.nodes.insert(node.id, node);
    }

    pub fn add_edge(&mut self, edge: ProofGraphEdge, meta: EdgeMetadata) -> Result<(), TraceError> {
        if !self.nodes.contains_key(&edge.from) {
            return Err(TraceError::UnknownNode(edge.from));
        }
        if !self.nodes.contains_key(&edge.to) {
            return Err(TraceError::UnknownNode(edge.to));
        }
        let idx = self.edges.len();
        self.outgoing.entry(edge.from).or_default().push(idx);
        self.incoming.entry(edge.to).or_default().push(idx);
        self.edges.push(RichGraphEdge { edge, meta });
        Ok(())
    }

    /// Deterministically rebuild a [`CausalProofGraph`] from a sequence of
    /// [`JournalEvent`]s under explicit [`TraceLimits`] (FL-INV-01 / FL-INV-07).
    pub fn rebuild_from_journal(
        events: &[JournalEvent],
        limits: TraceLimits,
    ) -> Result<Self, TraceError> {
        if events.len() > limits.max_events {
            return Err(TraceInconclusive::EventLimit.into());
        }
        let mut graph = Self::new();
        let mut sorted: Vec<&JournalEvent> = events.iter().collect();
        sorted.sort_by_key(|ev| ev.seq);

        let mut steps = 0u64;
        for ev in sorted {
            steps = steps.saturating_add(1);
            if steps > limits.max_steps {
                return Err(TraceInconclusive::StepLimit.into());
            }
            match &ev.payload {
                JournalEventPayload::Node(node) => {
                    if graph.node_count() >= limits.max_nodes && !graph.nodes.contains_key(&node.id)
                    {
                        return Err(TraceInconclusive::NodeLimit.into());
                    }
                    graph.add_node(node.clone());
                }
                JournalEventPayload::Edge { edge, meta } => {
                    if graph.edge_count() >= limits.max_edges {
                        return Err(TraceInconclusive::EdgeLimit.into());
                    }
                    graph.add_edge(edge.clone(), meta.clone())?;
                }
            }
        }
        Ok(graph)
    }

    /// Project this graph onto its **Welding-Law-enforced authoritative view**,
    /// containing ONLY [`AuthoritativeEdge`]s (`Complete` and `Conservative`).
    pub fn authoritative_view(&self) -> AuthoritativeGraphView<'_> {
        let mut auth_edges = Vec::new();
        let mut outgoing: BTreeMap<TraceId, Vec<usize>> = BTreeMap::new();
        let mut incoming: BTreeMap<TraceId, Vec<usize>> = BTreeMap::new();

        for rich in &self.edges {
            if let Some(auth) = AuthoritativeEdge::try_new(&rich.edge, rich.meta.clone()) {
                let idx = auth_edges.len();
                outgoing.entry(auth.from()).or_default().push(idx);
                incoming.entry(auth.to()).or_default().push(idx);
                auth_edges.push(auth);
            }
        }

        AuthoritativeGraphView {
            nodes: &self.nodes,
            decl_nodes: &self.decl_nodes,
            edges: auth_edges,
            outgoing,
            incoming,
        }
    }

    /// Compute the conservative potential cone that additionally traverses
    /// `Opaque` barriers and reports every opaque barrier node explicitly (§15.1).
    pub fn compute_conservative_potential_cone(
        &self,
        root: TraceId,
        limits: TraceLimits,
        cancel: &mut dyn FnMut() -> bool,
    ) -> Result<ConservativePotentialCone, TraceError> {
        if !self.nodes.contains_key(&root) {
            return Err(TraceError::UnknownNode(root));
        }
        let mut visited: BTreeSet<TraceId> = BTreeSet::new();
        let mut opaque_barriers: BTreeSet<TraceId> = BTreeSet::new();
        let mut queue: VecDeque<TraceId> = VecDeque::new();
        let mut steps = 0u64;
        visited.insert(root);
        queue.push_back(root);

        while let Some(cur) = queue.pop_front() {
            if cancel() {
                return Err(TraceInconclusive::Cancelled.into());
            }
            steps = steps.saturating_add(1);
            if steps > limits.max_steps {
                return Err(TraceInconclusive::StepLimit.into());
            }
            let Some(out_ids) = self.outgoing.get(&cur) else {
                continue;
            };
            for &idx in out_ids {
                if cancel() {
                    return Err(TraceInconclusive::Cancelled.into());
                }
                steps = steps.saturating_add(1);
                if steps > limits.max_steps {
                    return Err(TraceInconclusive::StepLimit.into());
                }
                let e = &self.edges[idx].edge;
                let permitted = matches!(
                    e.completeness,
                    CompletenessClass::Complete
                        | CompletenessClass::Conservative
                        | CompletenessClass::Opaque
                );
                if !permitted {
                    continue;
                }
                if e.completeness == CompletenessClass::Opaque {
                    opaque_barriers.insert(e.to);
                }
                if visited.insert(e.to) {
                    if visited.len() > limits.max_nodes {
                        return Err(TraceInconclusive::NodeLimit.into());
                    }
                    queue.push_back(e.to);
                }
            }
        }

        let affected = collect_declaration_names(&self.nodes, &visited);
        Ok(ConservativePotentialCone {
            root,
            affected,
            opaque_barriers: opaque_barriers.into_iter().collect(),
        })
    }

    /// Compute the minimal backward causal [`SemanticBlameSlice`] explaining
    /// `target` (may traverse `Observed`/`Inferred`/`Opaque` edges too, since
    /// blame slices are explanatory and never drive invalidation — §15.1/§15.3).
    pub fn compute_blame_slice(
        &self,
        target: TraceId,
        limits: TraceLimits,
        cancel: &mut dyn FnMut() -> bool,
    ) -> Result<SemanticBlameSlice, TraceError> {
        if !self.nodes.contains_key(&target) {
            return Err(TraceError::UnknownNode(target));
        }
        let mut visited: BTreeSet<TraceId> = BTreeSet::new();
        let mut slice_edge_indices: BTreeSet<usize> = BTreeSet::new();
        let mut queue: VecDeque<TraceId> = VecDeque::new();
        let mut steps = 0u64;
        visited.insert(target);
        queue.push_back(target);

        while let Some(cur) = queue.pop_front() {
            if cancel() {
                return Err(TraceInconclusive::Cancelled.into());
            }
            steps = steps.saturating_add(1);
            if steps > limits.max_steps {
                return Err(TraceInconclusive::StepLimit.into());
            }
            let Some(in_ids) = self.incoming.get(&cur) else {
                continue;
            };
            for &idx in in_ids {
                if cancel() {
                    return Err(TraceInconclusive::Cancelled.into());
                }
                steps = steps.saturating_add(1);
                if steps > limits.max_steps {
                    return Err(TraceInconclusive::StepLimit.into());
                }
                let e = &self.edges[idx].edge;
                slice_edge_indices.insert(idx);
                if visited.insert(e.from) {
                    if visited.len() > limits.max_nodes {
                        return Err(TraceInconclusive::NodeLimit.into());
                    }
                    queue.push_back(e.from);
                }
            }
        }

        // Topological causal ordering of the blame slice (upstream causes -> target).
        let ordered_ids = topo_order_subset(&visited, &self.edges, &slice_edge_indices);
        let nodes = ordered_ids
            .iter()
            .filter_map(|id| self.nodes.get(id).cloned())
            .collect();
        let edges = slice_edge_indices
            .into_iter()
            .map(|idx| self.edges[idx].edge.clone())
            .collect();

        Ok(SemanticBlameSlice {
            target,
            nodes,
            edges,
        })
    }

    /// Emit strictly advisory evidence-backed [`FragilitySignal`]s (§15.3c):
    /// flags declarations depending on `Opaque` edges, high rejected-instance
    /// backtracking chains, or high rebuild fan-out centrality.
    pub fn compute_fragility_signals(&self, high_fanout_threshold: u64) -> Vec<FragilitySignal> {
        let mut signals = Vec::new();
        for (decl_name, &node_id) in &self.decl_nodes {
            // 1. Opaque dependency signal.
            let opaque_count = self
                .incoming
                .get(&node_id)
                .map(|in_ids| {
                    in_ids
                        .iter()
                        .filter(|&&i| self.edges[i].edge.completeness == CompletenessClass::Opaque)
                        .count()
                })
                .unwrap_or(0);
            if opaque_count > 0 {
                signals.push(FragilitySignal {
                    declaration: decl_name.clone(),
                    description: format!(
                        "depends on {opaque_count} Opaque provenance edge(s) preventing precise invalidation"
                    ),
                    estimated_impact: self.direct_fanout(node_id).max(1),
                });
            }

            // 2. Rejected-instance backtracking fragility signal.
            let rejected_instances = self
                .incoming
                .get(&node_id)
                .map(|in_ids| {
                    in_ids
                        .iter()
                        .filter(|&&i| self.edges[i].edge.family == EdgeFamily::RejectsInstance)
                        .count()
                })
                .unwrap_or(0);
            if rejected_instances >= 3 {
                signals.push(FragilitySignal {
                    declaration: decl_name.clone(),
                    description: format!(
                        "instance resolution backtracked across {rejected_instances} rejected candidates"
                    ),
                    estimated_impact: self.direct_fanout(node_id).max(1),
                });
            }

            // 3. High rebuild centrality signal.
            let fanout = self.direct_fanout(node_id);
            if fanout >= high_fanout_threshold && high_fanout_threshold > 0 {
                signals.push(FragilitySignal {
                    declaration: decl_name.clone(),
                    description: format!(
                        "high rebuild centrality ({fanout} direct downstream dependents)"
                    ),
                    estimated_impact: fanout,
                });
            }
        }
        signals
    }

    fn direct_fanout(&self, node_id: TraceId) -> u64 {
        self.outgoing.get(&node_id).map_or(0, |v| v.len() as u64)
    }
}

/// Authoritative projection of a [`CausalProofGraph`] containing EXCLUSIVELY
/// [`AuthoritativeEdge`]s (`Complete` and `Conservative`).
///
/// Both impact-cone invalidation and `why-trusts` queries are defined ONLY on
/// this view so `Observed`/`Opaque`/`Inferred` edges are structurally excluded.
#[derive(Debug)]
pub struct AuthoritativeGraphView<'a> {
    nodes: &'a BTreeMap<TraceId, ProofGraphNode>,
    decl_nodes: &'a BTreeMap<Name, TraceId>,
    edges: Vec<AuthoritativeEdge>,
    outgoing: BTreeMap<TraceId, Vec<usize>>,
    incoming: BTreeMap<TraceId, Vec<usize>>,
}

impl<'a> AuthoritativeGraphView<'a> {
    pub fn authoritative_edge_count(&self) -> usize {
        self.edges.len()
    }

    pub fn edges(&self) -> &[AuthoritativeEdge] {
        &self.edges
    }

    /// Compute the authoritative [`ImpactCone`] from `root` for `kind` (§15.1).
    /// Guaranteed by construction to traverse ONLY `Complete` and `Conservative`
    /// edges matching `kind`.
    pub fn compute_impact_cone(
        &self,
        root: TraceId,
        kind: ImpactConeKind,
        limits: TraceLimits,
        cancel: &mut dyn FnMut() -> bool,
    ) -> Result<ImpactCone, TraceError> {
        if !self.nodes.contains_key(&root) {
            return Err(TraceError::UnknownNode(root));
        }

        let mut visited: BTreeSet<TraceId> = BTreeSet::new();
        let mut used_edges: BTreeSet<usize> = BTreeSet::new();
        let mut queue: VecDeque<TraceId> = VecDeque::new();
        let mut steps = 0u64;
        visited.insert(root);
        queue.push_back(root);

        while let Some(cur) = queue.pop_front() {
            if cancel() {
                return Err(TraceInconclusive::Cancelled.into());
            }
            steps = steps.saturating_add(1);
            if steps > limits.max_steps {
                return Err(TraceInconclusive::StepLimit.into());
            }
            let Some(out_ids) = self.outgoing.get(&cur) else {
                continue;
            };
            for &idx in out_ids {
                if cancel() {
                    return Err(TraceInconclusive::Cancelled.into());
                }
                steps = steps.saturating_add(1);
                if steps > limits.max_steps {
                    return Err(TraceInconclusive::StepLimit.into());
                }
                let auth_edge = &self.edges[idx];
                if !edge_family_in_impact_cone(auth_edge.family(), kind) {
                    continue;
                }
                used_edges.insert(idx);
                if visited.insert(auth_edge.to()) {
                    if visited.len() > limits.max_nodes {
                        return Err(TraceInconclusive::NodeLimit.into());
                    }
                    queue.push_back(auth_edge.to());
                }
            }
        }

        // Deterministic topological order over the affected subgraph.
        let topo_ids = topo_order_auth_subset(&visited, &self.edges, &used_edges);
        let mut affected = Vec::new();
        let mut seen_names = BTreeSet::new();
        for id in topo_ids {
            if let Some(node) = self.nodes.get(&id)
                && let Some(name) = node_primary_name(&node.kind)
                && seen_names.insert(name.clone())
            {
                affected.push(name);
            }
        }

        Ok(ImpactCone {
            kind,
            root,
            affected,
        })
    }

    /// Compute the authoritative [`TrustCone`] for `fln why-trusts <decl>`
    /// (§15.3c), walking `CheckedBy`, `CrossCheckedBy`, `Proves`, `Imports`,
    /// `LoadsLibrary`, and `SpawnsTool` edges over ONLY `Complete`/`Conservative`
    /// edges.
    pub fn compute_trust_cone(
        &self,
        root_decl: &Name,
        limits: TraceLimits,
        cancel: &mut dyn FnMut() -> bool,
    ) -> Result<TrustCone, TraceError> {
        let Some(&root_id) = self.decl_nodes.get(root_decl) else {
            return Ok(TrustCone {
                root: root_decl.clone(),
                path: Vec::new(),
            });
        };

        // Separate upstream-dependency traversal (`walk_incoming = true`) from
        // outgoing verifier/library/tool traversal (`walk_incoming = false`) so
        // walking `declA -> CheckedBy -> K1` NEVER walks incoming edges of `K1`
        // into unrelated declarations `declB -> CheckedBy -> K1`.
        let mut visited_upstream: BTreeSet<TraceId> = BTreeSet::new();
        let mut visited_verifier: BTreeSet<TraceId> = BTreeSet::new();
        let mut visited_any: BTreeSet<TraceId> = BTreeSet::new();
        let mut seen_entries: BTreeSet<(Name, EdgeFamily, u8)> = BTreeSet::new();
        let mut queue: VecDeque<(TraceId, bool)> = VecDeque::new();
        let mut path: Vec<TrustConeEntry> = Vec::new();
        let mut steps = 0u64;
        visited_upstream.insert(root_id);
        visited_any.insert(root_id);
        queue.push_back((root_id, true));

        while let Some((cur, walk_incoming)) = queue.pop_front() {
            if cancel() {
                return Err(TraceInconclusive::Cancelled.into());
            }
            steps = steps.saturating_add(1);
            if steps > limits.max_steps {
                return Err(TraceInconclusive::StepLimit.into());
            }
            // Walk incoming trust/dependency edges ONLY for upstream dependencies,
            // never for shared verifier/checker/library targets.
            if walk_incoming && let Some(in_ids) = self.incoming.get(&cur) {
                for &idx in in_ids {
                    if cancel() {
                        return Err(TraceInconclusive::Cancelled.into());
                    }
                    steps = steps.saturating_add(1);
                    if steps > limits.max_steps {
                        return Err(TraceInconclusive::StepLimit.into());
                    }
                    let e = &self.edges[idx];
                    if !is_trust_edge(e.family()) {
                        continue;
                    }
                    if let Some(src_node) = self.nodes.get(&e.from()) {
                        let entry_name = node_primary_name(&src_node.kind).unwrap_or_else(|| {
                            Name::num(Name::from_components(["node"]), e.from().0)
                        });
                        let comp = e.completeness().as_completeness();
                        let comp_tag = crate::journal::completeness_tag(comp);
                        if seen_entries.insert((entry_name.clone(), e.family(), comp_tag)) {
                            path.push(TrustConeEntry {
                                name: entry_name,
                                edge: e.family(),
                                completeness: comp,
                            });
                        }
                    }
                    if visited_upstream.insert(e.from()) {
                        visited_any.insert(e.from());
                        if visited_any.len() > limits.max_nodes {
                            return Err(TraceInconclusive::NodeLimit.into());
                        }
                        queue.push_back((e.from(), true));
                    }
                }
            }
            // Walk outgoing verifier/library/tool links; targets of those edges
            // may load further libraries or spawn tools, but do NOT walk incoming.
            if let Some(out_ids) = self.outgoing.get(&cur) {
                for &idx in out_ids {
                    if cancel() {
                        return Err(TraceInconclusive::Cancelled.into());
                    }
                    steps = steps.saturating_add(1);
                    if steps > limits.max_steps {
                        return Err(TraceInconclusive::StepLimit.into());
                    }
                    let e = &self.edges[idx];
                    let allowed_outgoing = if walk_incoming {
                        matches!(
                            e.family(),
                            EdgeFamily::CheckedBy
                                | EdgeFamily::CrossCheckedBy
                                | EdgeFamily::LoadsLibrary
                                | EdgeFamily::SpawnsTool
                        )
                    } else {
                        matches!(
                            e.family(),
                            EdgeFamily::LoadsLibrary | EdgeFamily::SpawnsTool
                        )
                    };
                    if !allowed_outgoing {
                        continue;
                    }
                    if let Some(dst_node) = self.nodes.get(&e.to()) {
                        let entry_name = node_primary_name(&dst_node.kind).unwrap_or_else(|| {
                            Name::num(Name::from_components(["node"]), e.to().0)
                        });
                        let comp = e.completeness().as_completeness();
                        let comp_tag = crate::journal::completeness_tag(comp);
                        if seen_entries.insert((entry_name.clone(), e.family(), comp_tag)) {
                            path.push(TrustConeEntry {
                                name: entry_name,
                                edge: e.family(),
                                completeness: comp,
                            });
                        }
                    }
                    if visited_verifier.insert(e.to()) {
                        visited_any.insert(e.to());
                        if visited_any.len() > limits.max_nodes {
                            return Err(TraceInconclusive::NodeLimit.into());
                        }
                        queue.push_back((e.to(), false));
                    }
                }
            }
        }

        Ok(TrustCone {
            root: root_decl.clone(),
            path,
        })
    }
}

fn edge_family_in_impact_cone(family: EdgeFamily, kind: ImpactConeKind) -> bool {
    match kind {
        ImpactConeKind::Interface => matches!(
            family,
            EdgeFamily::Imports
                | EdgeFamily::ReadsType
                | EdgeFamily::ReadsValue
                | EdgeFamily::Unfolds
                | EdgeFamily::UsesCoercion
                | EdgeFamily::Proves
        ),
        ImpactConeKind::Definitional => matches!(
            family,
            EdgeFamily::ReadsValue | EdgeFamily::Unfolds | EdgeFamily::CompilesTo
        ),
        ImpactConeKind::InstanceSearch => matches!(
            family,
            EdgeFamily::SelectsInstance
                | EdgeFamily::RejectsInstance
                | EdgeFamily::UsesSimpRule
                | EdgeFamily::UsesCoercion
        ),
        ImpactConeKind::Syntax => matches!(
            family,
            EdgeFamily::ExpandsFrom
                | EdgeFamily::GeneratedBy
                | EdgeFamily::ReadsGrammar
                | EdgeFamily::WritesGrammar
        ),
    }
}

const fn is_trust_edge(family: EdgeFamily) -> bool {
    matches!(
        family,
        EdgeFamily::Imports
            | EdgeFamily::ReadsType
            | EdgeFamily::ReadsValue
            | EdgeFamily::Proves
            | EdgeFamily::CheckedBy
            | EdgeFamily::CrossCheckedBy
            | EdgeFamily::LoadsLibrary
            | EdgeFamily::SpawnsTool
    )
}

fn node_primary_name(kind: &ProofGraphNodeKind) -> Option<Name> {
    match kind {
        ProofGraphNodeKind::Declaration { name } | ProofGraphNodeKind::Command { name } => {
            Some(name.clone())
        }
        ProofGraphNodeKind::MacroExpansion { macro_name } => Some(macro_name.clone()),
        ProofGraphNodeKind::InstanceSelection { instance, .. } => Some(instance.clone()),
        ProofGraphNodeKind::TacticStep { tactic } => Some(tactic.clone()),
        ProofGraphNodeKind::KernelVerdict { declaration, .. } => Some(declaration.clone()),
        ProofGraphNodeKind::SimpFiring { rule } => Some(rule.clone()),
        ProofGraphNodeKind::BuildFacet { target } => Some(target.clone()),
        ProofGraphNodeKind::SourceRange { .. }
        | ProofGraphNodeKind::SearchStep { .. }
        | ProofGraphNodeKind::CapabilitySession { .. } => None,
    }
}

fn collect_declaration_names(
    nodes: &BTreeMap<TraceId, ProofGraphNode>,
    ids: &BTreeSet<TraceId>,
) -> Vec<Name> {
    let mut names = BTreeSet::new();
    for id in ids {
        if let Some(node) = nodes.get(id)
            && let Some(name) = node_primary_name(&node.kind)
        {
            names.insert(name);
        }
    }
    names.into_iter().collect()
}

fn topo_order_subset(
    subset: &BTreeSet<TraceId>,
    edges: &[RichGraphEdge],
    edge_indices: &BTreeSet<usize>,
) -> Vec<TraceId> {
    let mut indeg: BTreeMap<TraceId, usize> = subset.iter().map(|&id| (id, 0)).collect();
    let mut adj: BTreeMap<TraceId, BTreeSet<TraceId>> = BTreeMap::new();
    for &idx in edge_indices {
        let e = &edges[idx].edge;
        if subset.contains(&e.from)
            && subset.contains(&e.to)
            && e.from != e.to
            && adj.entry(e.from).or_default().insert(e.to)
            && let Some(d) = indeg.get_mut(&e.to)
        {
            *d += 1;
        }
    }
    kahn_topo(subset, indeg, &adj)
}

fn topo_order_auth_subset(
    subset: &BTreeSet<TraceId>,
    edges: &[AuthoritativeEdge],
    edge_indices: &BTreeSet<usize>,
) -> Vec<TraceId> {
    let mut indeg: BTreeMap<TraceId, usize> = subset.iter().map(|&id| (id, 0)).collect();
    let mut adj: BTreeMap<TraceId, BTreeSet<TraceId>> = BTreeMap::new();
    for &idx in edge_indices {
        let e = &edges[idx];
        if subset.contains(&e.from())
            && subset.contains(&e.to())
            && e.from() != e.to()
            && adj.entry(e.from()).or_default().insert(e.to())
            && let Some(d) = indeg.get_mut(&e.to())
        {
            *d += 1;
        }
    }
    kahn_topo(subset, indeg, &adj)
}

fn kahn_topo(
    subset: &BTreeSet<TraceId>,
    mut indeg: BTreeMap<TraceId, usize>,
    adj: &BTreeMap<TraceId, BTreeSet<TraceId>>,
) -> Vec<TraceId> {
    let mut ready: BTreeSet<TraceId> = indeg
        .iter()
        .filter_map(|(&id, &d)| (d == 0).then_some(id))
        .collect();
    let mut order = Vec::with_capacity(subset.len());
    while let Some(cur) = ready.pop_first() {
        order.push(cur);
        if let Some(nexts) = adj.get(&cur) {
            for &nxt in nexts {
                if let Some(d) = indeg.get_mut(&nxt) {
                    *d = d.saturating_sub(1);
                    if *d == 0 {
                        ready.insert(nxt);
                    }
                }
            }
        }
    }
    if order.len() < subset.len() {
        let emitted: BTreeSet<TraceId> = order.iter().copied().collect();
        for &id in subset {
            if !emitted.contains(&id) {
                order.push(id);
            }
        }
    }
    order
}
