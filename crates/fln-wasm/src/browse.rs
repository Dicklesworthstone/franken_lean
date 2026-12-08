//! Bounded, paginated declaration browsing and dependency-graph slice
//! inspection over real decoded `.flnpack` capsules (plan §16.4b, bead
//! `fln-wasm-judge-browser-kvj`).
//!
//! Shares the exact single capsule decoding path (`decode_flnpack_capsule`)
//! with [`crate::verify_flnpack_capsule`] so declaration metadata and
//! dependency edges always reflect the verified independent-checker reading,
//! never a parallel unverified parser.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt;

use fln_checker::environment::{ConstantDeclaration, ConstantKind, ConstantSafety};
use fln_checker::wire::{ExprNode, WireExpr};
use fln_core::name::Name;
use fln_hash::domain::Digest;

use crate::transparency::ReceiptClaim;
use crate::{
    DecodedCapsule, Verdict, VerificationBudget, check_module_closure, decode_flnpack_capsule,
    hex_bytes, push_json_str, wire_name_to_core,
};

/// Canonical schema of paginated declaration browse responses.
pub const SCHEMA_WASM_JUDGE_BROWSE: &str = "fln.wasm-judge-browse/1";

/// Canonical schema of bounded dependency-graph slice responses.
pub const SCHEMA_WASM_JUDGE_DEPS: &str = "fln.wasm-judge-deps/1";

/// Hard upper bound on declarations returned in a single browse page.
pub const MAX_BROWSE_PAGE_SIZE: usize = 256;

/// Default maximum nodes visited during a dependency-graph slice query.
pub const DEFAULT_MAX_DEP_SLICE_NODES: usize = 512;

/// Default maximum BFS depth for a dependency-graph slice query.
pub const DEFAULT_MAX_DEP_SLICE_DEPTH: usize = 64;

/// Declaration family exposed by the WASM Judge browser without leaking
/// checker-internal types.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum DeclarationKind {
    Axiom,
    Theorem,
    Opaque,
    Definition,
    Inductive,
    Constructor,
    Recursor,
    Quotient,
}

impl DeclarationKind {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Axiom => "axiom",
            Self::Theorem => "theorem",
            Self::Opaque => "opaque",
            Self::Definition => "definition",
            Self::Inductive => "inductive",
            Self::Constructor => "constructor",
            Self::Recursor => "recursor",
            Self::Quotient => "quotient",
        }
    }

    pub(crate) const fn from_checker(kind: ConstantKind) -> Self {
        match kind {
            ConstantKind::Axiom => Self::Axiom,
            ConstantKind::Theorem => Self::Theorem,
            ConstantKind::Opaque => Self::Opaque,
            ConstantKind::Definition => Self::Definition,
            ConstantKind::Inductive => Self::Inductive,
            ConstantKind::Constructor => Self::Constructor,
            ConstantKind::Recursor => Self::Recursor,
            ConstantKind::Quotient => Self::Quotient,
        }
    }
}

/// Cryptographic capsule roots and receipt identifier extracted during the
/// single verified decode pass, ready to bind against a transparency
/// [`ReceiptClaim`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CapsuleBinding {
    pub capsule_receipt_id: Digest,
    pub base_root: Digest,
    pub result_root: Digest,
    pub declaration_count: u32,
}

impl CapsuleBinding {
    /// Convert this capsule binding into the pinned [`ReceiptClaim`] expected
    /// by [`crate::transparency::verify_receipt_attestation`].
    pub fn to_receipt_claim(&self) -> ReceiptClaim {
        ReceiptClaim::pinned(
            self.capsule_receipt_id,
            self.base_root,
            self.result_root,
            self.declaration_count,
        )
    }
}

/// Deterministic summary of one module inside a decoded capsule.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ModuleSummary {
    pub name: Name,
    pub imports: Vec<Name>,
    pub declaration_count: usize,
    pub base_root: Digest,
    pub result_root: Digest,
}

/// Deterministic summary of one declaration inside a decoded capsule.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DeclarationSummary {
    pub name: Name,
    pub module: Name,
    pub kind: DeclarationKind,
    pub is_unsafe: bool,
    pub level_params: Vec<Name>,
    pub reading_digest: Digest,
    pub direct_dependencies: Vec<Name>,
}

/// Query filter and pagination controls for [`CapsuleBrowser::browse_declarations`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BrowseQuery {
    /// Zero-based starting index into the matching sorted declaration stream.
    pub offset: usize,
    /// Requested page size (clamped to `1..=MAX_BROWSE_PAGE_SIZE`).
    pub page_size: usize,
    /// Optional exact module name filter.
    pub module_filter: Option<Name>,
    /// Optional declaration display-name prefix filter.
    pub name_prefix: Option<String>,
    /// Optional declaration kind filter.
    pub kind_filter: Option<DeclarationKind>,
}

impl Default for BrowseQuery {
    fn default() -> Self {
        Self {
            offset: 0,
            page_size: 50,
            module_filter: None,
            name_prefix: None,
            kind_filter: None,
        }
    }
}

/// One bounded, deterministic page of declarations from a capsule.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DeclarationPage {
    pub verdict_status: &'static str,
    pub accepted: bool,
    pub offset: usize,
    pub page_size: usize,
    pub total_matching: usize,
    pub has_more: bool,
    pub items: Vec<DeclarationSummary>,
}

impl DeclarationPage {
    /// Deterministic JSON rendering under [`SCHEMA_WASM_JUDGE_BROWSE`].
    pub fn to_json(&self) -> String {
        use std::fmt::Write as _;

        let mut out = String::with_capacity(512);
        out.push_str("{\"schema\":");
        push_json_str(&mut out, SCHEMA_WASM_JUDGE_BROWSE);
        out.push_str(",\"verdict_status\":");
        push_json_str(&mut out, self.verdict_status);
        let _ = write!(
            out,
            ",\"accepted\":{},\"offset\":{},\"page_size\":{},\"total_matching\":{},\"has_more\":{},\"items\":[",
            self.accepted, self.offset, self.page_size, self.total_matching, self.has_more
        );
        for (idx, item) in self.items.iter().enumerate() {
            if idx > 0 {
                out.push(',');
            }
            out.push_str("{\"name\":");
            push_json_str(&mut out, &item.name.to_display_string());
            out.push_str(",\"module\":");
            push_json_str(&mut out, &item.module.to_display_string());
            out.push_str(",\"kind\":");
            push_json_str(&mut out, item.kind.as_str());
            let _ = write!(out, ",\"is_unsafe\":{},\"level_params\":[", item.is_unsafe);
            for (lp_idx, lp) in item.level_params.iter().enumerate() {
                if lp_idx > 0 {
                    out.push(',');
                }
                push_json_str(&mut out, &lp.to_display_string());
            }
            out.push_str("],\"reading_digest\":");
            push_json_str(&mut out, &hex_bytes(&item.reading_digest.0));
            out.push_str(",\"direct_dependencies\":[");
            for (dep_idx, dep) in item.direct_dependencies.iter().enumerate() {
                if dep_idx > 0 {
                    out.push(',');
                }
                push_json_str(&mut out, &dep.to_display_string());
            }
            out.push_str("]}");
        }
        out.push_str("]}");
        out
    }
}

/// Errors from bounded dependency-graph slice queries.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BrowseError {
    /// The requested declaration name is not present in the capsule.
    UnknownDeclaration(Name),
    /// Caller supplied a zero node bound.
    InvalidBudget,
    /// Dependency traversal exceeded the caller's node or depth bound (FL-INV-07:
    /// fail-closed rather than silently returning a truncated trust cone).
    BudgetExceeded {
        root: Name,
        visited_nodes: usize,
        max_nodes: usize,
        max_depth: usize,
    },
}

impl fmt::Display for BrowseError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::UnknownDeclaration(name) => {
                write!(
                    f,
                    "declaration {} not found in capsule",
                    name.to_display_string()
                )
            }
            Self::InvalidBudget => write!(f, "dependency slice max_nodes must be non-zero"),
            Self::BudgetExceeded {
                root,
                visited_nodes,
                max_nodes,
                max_depth,
            } => write!(
                f,
                "dependency slice for {} exceeded budget (visited={visited_nodes}, max_nodes={max_nodes}, max_depth={max_depth})",
                root.to_display_string()
            ),
        }
    }
}

/// One node in a bounded dependency-graph slice.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DependencySliceNode {
    pub name: Name,
    pub module: Option<Name>,
    pub kind: Option<DeclarationKind>,
    pub depth: usize,
    pub in_capsule: bool,
    pub direct_dependencies: Vec<Name>,
}

/// Bounded transitive dependency-graph slice rooted at one declaration.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DependencyClosureSlice {
    pub verdict_status: &'static str,
    pub accepted: bool,
    pub root: Name,
    pub max_depth_reached: usize,
    pub nodes: Vec<DependencySliceNode>,
    pub edges: Vec<(Name, Name)>,
    pub axioms_in_slice: Vec<Name>,
    pub external_references: Vec<Name>,
}

impl DependencyClosureSlice {
    /// Deterministic JSON rendering under [`SCHEMA_WASM_JUDGE_DEPS`].
    pub fn to_json(&self) -> String {
        use std::fmt::Write as _;

        let mut out = String::with_capacity(512);
        out.push_str("{\"schema\":");
        push_json_str(&mut out, SCHEMA_WASM_JUDGE_DEPS);
        out.push_str(",\"verdict_status\":");
        push_json_str(&mut out, self.verdict_status);
        let _ = write!(out, ",\"accepted\":{},\"root\":", self.accepted);
        push_json_str(&mut out, &self.root.to_display_string());
        let _ = write!(
            out,
            ",\"max_depth_reached\":{},\"node_count\":{},\"edge_count\":{},\"axioms_in_slice\":[",
            self.max_depth_reached,
            self.nodes.len(),
            self.edges.len()
        );
        for (idx, ax) in self.axioms_in_slice.iter().enumerate() {
            if idx > 0 {
                out.push(',');
            }
            push_json_str(&mut out, &ax.to_display_string());
        }
        out.push_str("],\"external_references\":[");
        for (idx, ext) in self.external_references.iter().enumerate() {
            if idx > 0 {
                out.push(',');
            }
            push_json_str(&mut out, &ext.to_display_string());
        }
        out.push_str("],\"nodes\":[");
        for (idx, node) in self.nodes.iter().enumerate() {
            if idx > 0 {
                out.push(',');
            }
            out.push_str("{\"name\":");
            push_json_str(&mut out, &node.name.to_display_string());
            out.push_str(",\"module\":");
            match &node.module {
                Some(m) => push_json_str(&mut out, &m.to_display_string()),
                None => out.push_str("null"),
            }
            out.push_str(",\"kind\":");
            match node.kind {
                Some(k) => push_json_str(&mut out, k.as_str()),
                None => out.push_str("null"),
            }
            let _ = write!(
                out,
                ",\"depth\":{},\"in_capsule\":{},\"direct_dependencies\":[",
                node.depth, node.in_capsule
            );
            for (d_idx, dep) in node.direct_dependencies.iter().enumerate() {
                if d_idx > 0 {
                    out.push(',');
                }
                push_json_str(&mut out, &dep.to_display_string());
            }
            out.push_str("]}");
        }
        out.push_str("],\"edges\":[");
        for (idx, (from, to)) in self.edges.iter().enumerate() {
            if idx > 0 {
                out.push(',');
            }
            out.push('[');
            push_json_str(&mut out, &from.to_display_string());
            out.push(',');
            push_json_str(&mut out, &to.to_display_string());
            out.push(']');
        }
        out.push_str("]}");
        out
    }
}

/// Verified, indexed capsule declaration & dependency browser.
#[derive(Debug, Clone)]
pub struct CapsuleBrowser {
    verdict: Verdict,
    binding: CapsuleBinding,
    modules: Vec<ModuleSummary>,
    declarations: BTreeMap<Name, DeclarationSummary>,
    ordered_names: Vec<Name>,
}

impl CapsuleBrowser {
    /// The independent checker verdict for this capsule.
    pub fn verdict(&self) -> &Verdict {
        &self.verdict
    }

    /// Returns `true` strictly when the independent checker accepted the entire
    /// capsule (`Verdict::Accepted`).
    pub fn is_verified_accepted(&self) -> bool {
        self.verdict.is_accepted()
    }

    /// Capsule roots and receipt identifier for transparency attestation.
    pub fn binding(&self) -> &CapsuleBinding {
        &self.binding
    }

    /// Module summaries in deterministic canonical order.
    pub fn modules(&self) -> &[ModuleSummary] {
        &self.modules
    }

    /// Total unique declarations indexed across the capsule.
    pub fn declaration_count(&self) -> usize {
        self.declarations.len()
    }

    /// Look up one declaration by its exact Lean [`Name`].
    pub fn get_declaration(&self, name: &Name) -> Option<&DeclarationSummary> {
        self.declarations.get(name)
    }

    /// Return a bounded, deterministic page of declarations matching `query`.
    pub fn browse_declarations(&self, query: &BrowseQuery) -> DeclarationPage {
        let effective_page_size = query.page_size.clamp(1, MAX_BROWSE_PAGE_SIZE);
        let mut matching = Vec::new();
        for name in &self.ordered_names {
            let Some(summary) = self.declarations.get(name) else {
                continue;
            };
            if let Some(module_filter) = &query.module_filter
                && &summary.module != module_filter
            {
                continue;
            }
            if let Some(kind_filter) = query.kind_filter
                && summary.kind != kind_filter
            {
                continue;
            }
            if let Some(prefix) = &query.name_prefix
                && !summary
                    .name
                    .to_display_string()
                    .starts_with(prefix.as_str())
            {
                continue;
            }
            matching.push(summary);
        }

        let total_matching = matching.len();
        let start = query.offset.min(total_matching);
        let end = start
            .saturating_add(effective_page_size)
            .min(total_matching);
        let items = matching[start..end].iter().map(|s| (*s).clone()).collect();
        let has_more = end < total_matching;

        DeclarationPage {
            verdict_status: self.verdict.status(),
            accepted: self.verdict.is_accepted(),
            offset: start,
            page_size: effective_page_size,
            total_matching,
            has_more,
            items,
        }
    }

    /// Traverse the bounded transitive dependency slice rooted at `root`.
    ///
    /// Uses deterministic BFS with lexicographically sorted neighbor expansion,
    /// handles cycles safely, and fails closed with [`BrowseError::BudgetExceeded`]
    /// if the slice exceeds `max_nodes` or `max_depth` (FL-INV-07).
    pub fn dependency_closure(
        &self,
        root: &Name,
        max_nodes: usize,
        max_depth: usize,
    ) -> Result<DependencyClosureSlice, BrowseError> {
        if max_nodes == 0 {
            return Err(BrowseError::InvalidBudget);
        }
        if !self.declarations.contains_key(root) {
            return Err(BrowseError::UnknownDeclaration(root.clone()));
        }

        let mut visited: BTreeSet<Name> = BTreeSet::new();
        let mut queue: VecDeque<(Name, usize)> = VecDeque::new();
        let mut nodes: Vec<DependencySliceNode> = Vec::new();
        let mut edges_set: BTreeSet<(Name, Name)> = BTreeSet::new();
        let mut axioms: BTreeSet<Name> = BTreeSet::new();
        let mut externals: BTreeSet<Name> = BTreeSet::new();
        let mut max_depth_reached = 0usize;

        visited.insert(root.clone());
        queue.push_back((root.clone(), 0));

        while let Some((current, depth)) = queue.pop_front() {
            max_depth_reached = max_depth_reached.max(depth);
            if let Some(decl) = self.declarations.get(&current) {
                if decl.kind == DeclarationKind::Axiom {
                    axioms.insert(current.clone());
                }
                for dep in &decl.direct_dependencies {
                    edges_set.insert((current.clone(), dep.clone()));
                    if !visited.contains(dep) {
                        let next_depth = depth.saturating_add(1);
                        if next_depth > max_depth || visited.len() >= max_nodes {
                            return Err(BrowseError::BudgetExceeded {
                                root: root.clone(),
                                visited_nodes: visited.len(),
                                max_nodes,
                                max_depth,
                            });
                        }
                        visited.insert(dep.clone());
                        queue.push_back((dep.clone(), next_depth));
                    }
                }
                nodes.push(DependencySliceNode {
                    name: current,
                    module: Some(decl.module.clone()),
                    kind: Some(decl.kind),
                    depth,
                    in_capsule: true,
                    direct_dependencies: decl.direct_dependencies.clone(),
                });
            } else {
                externals.insert(current.clone());
                nodes.push(DependencySliceNode {
                    name: current,
                    module: None,
                    kind: None,
                    depth,
                    in_capsule: false,
                    direct_dependencies: Vec::new(),
                });
            }
        }

        nodes.sort_by(|a, b| a.depth.cmp(&b.depth).then_with(|| a.name.cmp(&b.name)));

        Ok(DependencyClosureSlice {
            verdict_status: self.verdict.status(),
            accepted: self.verdict.is_accepted(),
            root: root.clone(),
            max_depth_reached,
            nodes,
            edges: edges_set.into_iter().collect(),
            axioms_in_slice: axioms.into_iter().collect(),
            external_references: externals.into_iter().collect(),
        })
    }
}

/// Combined result of decoding, independently checking, and indexing a sealed
/// `.flnpack` capsule in one pass.
#[derive(Debug, Clone)]
pub struct CapsuleInspectionReport {
    /// Independent checker verdict for the capsule.
    pub verdict: Verdict,
    /// Capsule roots and receipt identifier when the semantic profile decoded.
    pub binding: Option<CapsuleBinding>,
    /// Bounded browser over decoded declarations when decoding and indexing
    /// succeeded within budget.
    pub browser: Option<CapsuleBrowser>,
}

/// Decode, independently verify through `fln-checker`, and index a sealed
/// `.flnpack` capsule for bounded browsing and dependency-slice inspection.
///
/// Shares the exact decoding and verification path of
/// [`crate::verify_flnpack_capsule`]. Browser indexing is also bounded by
/// `budget.max_steps`; if indexing exhausts the step budget after checking,
/// the report fails closed as `Verdict::Inconclusive` with no partial browser
/// or binding (FL-INV-07).
pub fn inspect_flnpack_capsule(
    bytes: &[u8],
    budget: VerificationBudget,
) -> CapsuleInspectionReport {
    let decoded = match decode_flnpack_capsule(bytes, budget) {
        Ok(decoded) => decoded,
        Err(verdict) => {
            return CapsuleInspectionReport {
                verdict,
                binding: None,
                browser: None,
            };
        }
    };

    let verdict = check_module_closure(&decoded.modules, budget);
    let declaration_count = match &verdict {
        Verdict::Accepted { declarations } => *declarations,
        _ => decoded.modules.iter().fold(0u32, |acc, m| {
            acc.saturating_add(u32::try_from(m.constants.len()).unwrap_or(u32::MAX))
        }),
    };
    let binding = CapsuleBinding {
        capsule_receipt_id: decoded.receipt_id.digest(),
        base_root: decoded.base_root,
        result_root: decoded.result_root,
        declaration_count,
    };

    match build_browser(&decoded, verdict.clone(), binding.clone(), budget.max_steps) {
        Ok(browser) => CapsuleInspectionReport {
            verdict,
            binding: Some(binding),
            browser: Some(browser),
        },
        Err(reason) => {
            let final_verdict = match verdict {
                Verdict::Accepted { declarations } => Verdict::Inconclusive {
                    verified_so_far: declarations,
                    reason,
                },
                other => other,
            };
            CapsuleInspectionReport {
                verdict: final_verdict,
                binding: None,
                browser: None,
            }
        }
    }
}

fn topological_module_indices(modules: &[crate::DecodedModule]) -> Vec<usize> {
    let by_name: BTreeMap<_, _> = modules
        .iter()
        .enumerate()
        .map(|(idx, m)| (&m.name, idx))
        .collect();
    let mut pending = vec![0usize; modules.len()];
    let mut dependants: Vec<Vec<usize>> = vec![Vec::new(); modules.len()];
    let mut ready: BTreeSet<usize> = BTreeSet::new();

    for (idx, module) in modules.iter().enumerate() {
        let mut seen = BTreeSet::new();
        for import in &module.imports {
            if let Some(&dep) = by_name.get(import)
                && seen.insert(dep)
            {
                dependants[dep].push(idx);
            }
        }
        pending[idx] = seen.len();
        if pending[idx] == 0 {
            ready.insert(idx);
        }
    }

    let mut order = Vec::with_capacity(modules.len());
    while let Some(idx) = ready.pop_first() {
        order.push(idx);
        for &dep in &dependants[idx] {
            pending[dep] = pending[dep].saturating_sub(1);
            if pending[dep] == 0 {
                ready.insert(dep);
            }
        }
    }

    // If a rejected/malformed capsule contained an import cycle, append any
    // unvisited modules deterministically by canonical index so indexing never
    // drops entries.
    if order.len() < modules.len() {
        let mut visited = vec![false; modules.len()];
        for &idx in &order {
            visited[idx] = true;
        }
        for (idx, was_visited) in visited.into_iter().enumerate() {
            if !was_visited {
                order.push(idx);
            }
        }
    }
    order
}

fn build_browser(
    decoded: &DecodedCapsule,
    verdict: Verdict,
    binding: CapsuleBinding,
    max_steps: u64,
) -> Result<CapsuleBrowser, String> {
    let mut remaining_work = max_steps;
    let mut modules = Vec::with_capacity(decoded.modules.len());
    let mut declarations: BTreeMap<Name, DeclarationSummary> = BTreeMap::new();

    for module in &decoded.modules {
        let mut imports = module.imports.clone();
        imports.sort();
        imports.dedup();
        modules.push(ModuleSummary {
            name: module.name.clone(),
            imports,
            declaration_count: module.constants.len(),
            base_root: module.base_root,
            result_root: module.result_root,
        });
    }

    // Index declarations in topological import order so defining modules
    // always precede downstream modules that carry compatible theorem or
    // erased-axiom repeats (even when the importer sorts earlier by name).
    let mut elided_theorems: BTreeSet<Name> = BTreeSet::new();
    for module_idx in topological_module_indices(&decoded.modules) {
        let module = &decoded.modules[module_idx];
        for entry in &module.constants {
            charge_work(&mut remaining_work, 1)?;
            let decl_name = wire_name_to_core(entry.name());
            let declaration = entry.declaration();
            let kind = DeclarationKind::from_checker(declaration.kind());
            let is_elided = declaration.has_elided_theorem_body();
            if let Some(existing) = declarations.get(&decl_name) {
                let upgrades_erased_axiom =
                    existing.kind == DeclarationKind::Axiom && kind != DeclarationKind::Axiom;
                let upgrades_elided_body =
                    elided_theorems.contains(&decl_name) && declaration.body_value().is_some();
                if !upgrades_erased_axiom && !upgrades_elided_body {
                    continue;
                }
            }
            if is_elided {
                elided_theorems.insert(decl_name.clone());
            } else {
                elided_theorems.remove(&decl_name);
            }
            let direct_dependencies =
                collect_direct_dependencies(&decl_name, declaration, &mut remaining_work)?;
            let level_params = declaration
                .level_parameters()
                .iter()
                .map(wire_name_to_core)
                .collect();
            let summary = DeclarationSummary {
                name: decl_name.clone(),
                module: module.name.clone(),
                kind,
                is_unsafe: declaration.safety() == ConstantSafety::Unsafe,
                level_params,
                reading_digest: entry.reading_digest(),
                direct_dependencies,
            };
            declarations.insert(decl_name, summary);
        }
    }

    modules.sort_by(|a, b| a.name.cmp(&b.name));
    let ordered_names: Vec<Name> = declarations.keys().cloned().collect();

    Ok(CapsuleBrowser {
        verdict,
        binding,
        modules,
        declarations,
        ordered_names,
    })
}

fn collect_direct_dependencies(
    self_name: &Name,
    declaration: &ConstantDeclaration,
    remaining_work: &mut u64,
) -> Result<Vec<Name>, String> {
    let mut deps: BTreeSet<Name> = BTreeSet::new();

    collect_expr_deps(declaration.type_(), &mut deps, remaining_work)?;
    if let Some(body) = declaration.body_value() {
        collect_expr_deps(body, &mut deps, remaining_work)?;
    }
    if let Some(ctor) = declaration.constructor_metadata() {
        charge_work(remaining_work, 1)?;
        deps.insert(wire_name_to_core(ctor.inductive()));
    }
    if let Some(rec) = declaration.recursor_metadata() {
        for name in rec.mutual() {
            charge_work(remaining_work, 1)?;
            deps.insert(wire_name_to_core(name));
        }
        for rule in rec.rules() {
            charge_work(remaining_work, 1)?;
            deps.insert(wire_name_to_core(rule.constructor()));
            collect_expr_deps(rule.rhs(), &mut deps, remaining_work)?;
        }
    }
    if let Some(ind) = declaration.inductive_metadata() {
        for name in ind.mutual() {
            charge_work(remaining_work, 1)?;
            deps.insert(wire_name_to_core(name));
        }
        // An inductive type's soundness depends on its constructors' field
        // types (and any axioms they mention), even when the type header
        // itself does not syntactically reference the constructors.
        for ctor in ind.constructors() {
            charge_work(remaining_work, 1)?;
            deps.insert(wire_name_to_core(ctor));
        }
    }

    deps.remove(self_name);
    Ok(deps.into_iter().collect())
}

fn collect_expr_deps(
    expr: &WireExpr,
    deps: &mut BTreeSet<Name>,
    remaining_work: &mut u64,
) -> Result<(), String> {
    charge_work(remaining_work, expr.nodes().len() as u64)?;
    for node in expr.nodes() {
        match node {
            ExprNode::Constant { name, .. } => {
                deps.insert(wire_name_to_core(name));
            }
            ExprNode::Projection { structure_name, .. } => {
                deps.insert(wire_name_to_core(structure_name));
            }
            _ => {}
        }
    }
    Ok(())
}

fn charge_work(remaining: &mut u64, cost: u64) -> Result<(), String> {
    match remaining.checked_sub(cost) {
        Some(next) => {
            *remaining = next;
            Ok(())
        }
        None => Err("capsule browser indexing step budget exhausted".to_owned()),
    }
}
