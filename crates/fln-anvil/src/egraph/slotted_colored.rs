//! **Slotted + Colored E-Graphs** for binder-aware alpha-equivalence and
//! assumption-colored hypothesis branch sharing (Schneider et al. 2024 +
//! Singher–Shachar 2023; Alien Graveyard A5 / §6.6; beads
//! `fln-rc1218-bridge-program-gtxv.21` & `.22`).
//!
//! # Key Guarantees
//! - **Native alpha-equivalence & capture avoidance (Slots):** every e-node
//!   carries explicit `SlotId` binders and child slot mappings canonicalized by
//!   first-occurrence order, so `λ x. f x y` and `λ z. f z y` automatically
//!   occupy the same e-class without exponential de Bruijn shifting.
//! - **Zero-clone assumption-colored branch sharing (Colors):** `ColorId::BASE`
//!   holds shared assumption-free equalities; hypothesis branches fork a
//!   [`ColorId`] inheriting all ancestor equalities while enforcing **strict
//!   sibling isolation** (an equality asserted in color `c1` propagates
//!   congruence inside `c1` and NEVER leaks into `BASE` or sibling `c2`).
//! - **FL-INV-06 tamper resistance:** colored proof extraction records exact
//!   per-step `(lhs, rhs, rule, color)` justification chains verified by
//!   [`verify_colored_proof`] — any tampered step or cross-color leak fails
//!   closed!

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use fln_core::expr::{BinderInfo, Expr, ExprNode};
use fln_core::name::Name;

/// A bound or free slot identifier inside a Slotted E-Graph.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SlotId(pub u32);

/// An assumption color identifier (`ColorId::BASE = ColorId(0)` is shared).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ColorId(pub u32);

impl ColorId {
    /// Assumption-free shared base layer inherited by every branch color.
    pub const BASE: Self = Self(0);
}

/// An e-class identifier in a [`SlottedColoredEGraph`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SlottedClassId(pub u32);

/// Reference to a child e-class paired with a slot renaming `(child_slot -> parent_slot)`.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct AppliedClass {
    pub class: SlottedClassId,
    /// Sorted list of `(child_slot, parent_slot)` slot-application pairs.
    pub slot_map: Vec<(SlotId, SlotId)>,
}

/// A binder-aware Slotted E-Node (supporting `App`, `Lam`, `ForallE`, `Const`, `SlotVar`).
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SlottedENode {
    /// Free/bound slot reference.
    SlotVar(SlotId),
    /// Named constant/function application `head(children...)`.
    App {
        head: Name,
        children: Vec<AppliedClass>,
    },
    /// Lambda binder `λ (s : ty) => body` (binding `bound_slot` inside `body`!).
    Lam {
        binder_info: u8,
        bound_slot: SlotId,
        ty: AppliedClass,
        body: AppliedClass,
    },
    /// Dependent product `∀ (s : dom) -> cod` (binding `bound_slot` inside `cod`!).
    Forall {
        binder_info: u8,
        bound_slot: SlotId,
        dom: AppliedClass,
        cod: AppliedClass,
    },
}

/// Canonicalize `node` under alpha-equivalence by renaming every bound and free
/// slot deterministically in first-occurrence order (`SlotId(0), SlotId(1), ...`),
/// returning `(canonical_node, canonical_to_original_free_slots)`.
pub fn canonicalize_slotted_node(node: &SlottedENode) -> (SlottedENode, Vec<(SlotId, SlotId)>) {
    let mut free_map: BTreeMap<SlotId, SlotId> = BTreeMap::new();
    let mut rev_free: Vec<(SlotId, SlotId)> = Vec::new();
    let mut next_free = 0u32;

    let mut intern_free = |s: SlotId| -> SlotId {
        if let Some(&c) = free_map.get(&s) {
            return c;
        }
        let assigned = SlotId(next_free);
        next_free += 1;
        free_map.insert(s, assigned);
        rev_free.push((assigned, s));
        assigned
    };

    let canonical = match node {
        SlottedENode::SlotVar(s) => SlottedENode::SlotVar(intern_free(*s)),
        SlottedENode::App { head, children } => {
            let mut new_children = Vec::with_capacity(children.len());
            for ch in children {
                let mut sm = Vec::with_capacity(ch.slot_map.len());
                for &(cs, ps) in &ch.slot_map {
                    sm.push((cs, intern_free(ps)));
                }
                sm.sort_unstable();
                new_children.push(AppliedClass {
                    class: ch.class,
                    slot_map: sm,
                });
            }
            SlottedENode::App {
                head: head.clone(),
                children: new_children,
            }
        }
        SlottedENode::Lam {
            binder_info,
            bound_slot,
            ty,
            body,
        } => {
            let mut ty_sm = Vec::with_capacity(ty.slot_map.len());
            for &(cs, ps) in &ty.slot_map {
                ty_sm.push((cs, intern_free(ps)));
            }
            ty_sm.sort_unstable();

            // Canonical bound slot uses high sentinel range so it can never collide
            // with free slots `0..next_free` (100% capture-avoiding!).
            let canon_bound = SlotId(0x8000_0000);
            let mut body_sm = Vec::with_capacity(body.slot_map.len());
            for &(cs, ps) in &body.slot_map {
                let mapped = if ps == *bound_slot {
                    canon_bound
                } else {
                    intern_free(ps)
                };
                body_sm.push((cs, mapped));
            }
            body_sm.sort_unstable();

            SlottedENode::Lam {
                binder_info: *binder_info,
                bound_slot: canon_bound,
                ty: AppliedClass {
                    class: ty.class,
                    slot_map: ty_sm,
                },
                body: AppliedClass {
                    class: body.class,
                    slot_map: body_sm,
                },
            }
        }
        SlottedENode::Forall {
            binder_info,
            bound_slot,
            dom,
            cod,
        } => {
            let mut dom_sm = Vec::with_capacity(dom.slot_map.len());
            for &(cs, ps) in &dom.slot_map {
                dom_sm.push((cs, intern_free(ps)));
            }
            dom_sm.sort_unstable();

            let canon_bound = SlotId(0x8000_0000);
            let mut cod_sm = Vec::with_capacity(cod.slot_map.len());
            for &(cs, ps) in &cod.slot_map {
                let mapped = if ps == *bound_slot {
                    canon_bound
                } else {
                    intern_free(ps)
                };
                cod_sm.push((cs, mapped));
            }
            cod_sm.sort_unstable();

            SlottedENode::Forall {
                binder_info: *binder_info,
                bound_slot: canon_bound,
                dom: AppliedClass {
                    class: dom.class,
                    slot_map: dom_sm,
                },
                cod: AppliedClass {
                    class: cod.class,
                    slot_map: cod_sm,
                },
            }
        }
    };

    (canonical, rev_free)
}

/// One recorded equality edge inside a colored proof forest.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ColoredProofStep {
    pub from: SlottedClassId,
    pub to: SlottedClassId,
    pub rule: Name,
    pub color: ColorId,
}

/// Self-contained colored equality proof extracted from [`SlottedColoredEGraph`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ColoredEqualityProof {
    pub target_color: ColorId,
    pub start: SlottedClassId,
    pub end: SlottedClassId,
    pub steps: Vec<ColoredProofStep>,
}

/// Typed refusal returned by [`SlottedColoredEGraph::verify_colored_proof`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ColoredProofError {
    EndpointMismatch,
    BrokenChain {
        step_index: usize,
    },
    ColorLeak {
        step_index: usize,
        step_color: ColorId,
        target_color: ColorId,
    },
    UnknownEdge {
        step_index: usize,
    },
}

/// Union-find + congruence state for one assumption [`ColorId`].
#[derive(Debug, Clone)]
struct ColorLayer {
    parent_color: Option<ColorId>,
    /// Persistent overlay parent pointers (only classes merged in this color).
    uf_parent: BTreeMap<SlottedClassId, SlottedClassId>,
    /// Explicit undirected justification edges belonging to this color.
    edges: Vec<ColoredProofStep>,
}

impl ColorLayer {
    fn new(parent_color: Option<ColorId>) -> Self {
        Self {
            parent_color,
            uf_parent: BTreeMap::new(),
            edges: Vec::new(),
        }
    }
}

/// Deterministic **Slotted + Colored E-Graph** with alpha-equivalent interning,
/// zero-clone hypothesis-colored congruence closure, and FL-INV-06 proof extraction.
#[derive(Debug, Clone)]
pub struct SlottedColoredEGraph {
    next_class: u32,
    next_color: u32,
    /// Canonical alpha-normalized node -> owning e-class (base layer).
    hashcons: BTreeMap<SlottedENode, SlottedClassId>,
    /// All canonical e-nodes per base e-class (for colored congruence propagation).
    class_nodes: BTreeMap<SlottedClassId, Vec<SlottedENode>>,
    /// Free slots exposed by each e-class.
    class_slots: BTreeMap<SlottedClassId, Vec<SlotId>>,
    /// Per-color overlay union-find & proof-forest edges (`ColorId::BASE` always present).
    colors: BTreeMap<ColorId, ColorLayer>,
}

impl Default for SlottedColoredEGraph {
    fn default() -> Self {
        Self::new()
    }
}

impl SlottedColoredEGraph {
    pub fn new() -> Self {
        let mut colors = BTreeMap::new();
        colors.insert(ColorId::BASE, ColorLayer::new(None));
        Self {
            next_class: 0,
            next_color: 1,
            hashcons: BTreeMap::new(),
            class_nodes: BTreeMap::new(),
            class_slots: BTreeMap::new(),
            colors,
        }
    }

    pub fn class_count(&self) -> usize {
        self.class_nodes.len()
    }

    pub fn color_count(&self) -> usize {
        self.colors.len()
    }

    /// Fork a fresh assumption color inheriting all equalities of `parent_color`
    /// in O(1) without cloning the base e-graph!
    pub fn fork_color(&mut self, parent_color: ColorId) -> Option<ColorId> {
        if !self.colors.contains_key(&parent_color) {
            return None;
        }
        let cid = ColorId(self.next_color);
        self.next_color = self.next_color.checked_add(1)?;
        self.colors.insert(cid, ColorLayer::new(Some(parent_color)));
        Some(cid)
    }

    /// Ancestor chain of `color` from `color` up to [`ColorId::BASE`].
    pub fn ancestor_colors(&self, mut color: ColorId) -> BTreeSet<ColorId> {
        let mut set = BTreeSet::new();
        while let Some(layer) = self.colors.get(&color) {
            if !set.insert(color) {
                break;
            }
            match layer.parent_color {
                Some(p) => color = p,
                None => break,
            }
        }
        set
    }

    /// Find canonical representative of `id` within `color` (consulting `color`
    /// and its ancestor layers up to `ColorId::BASE`, never mutating sibling colors!).
    pub fn find_in_color(&self, color: ColorId, mut id: SlottedClassId) -> SlottedClassId {
        let chain = self.color_chain_bottom_up(color);
        loop {
            let mut next = id;
            for &c in &chain {
                if let Some(layer) = self.colors.get(&c)
                    && let Some(&p) = layer.uf_parent.get(&next)
                    && p != next
                {
                    next = p;
                    break;
                }
            }
            if next == id {
                return id;
            }
            id = next;
        }
    }

    fn color_chain_bottom_up(&self, mut color: ColorId) -> Vec<ColorId> {
        let mut out = Vec::new();
        let mut seen = BTreeSet::new();
        while let Some(layer) = self.colors.get(&color) {
            if !seen.insert(color) {
                break;
            }
            out.push(color);
            match layer.parent_color {
                Some(p) => color = p,
                None => break,
            }
        }
        out
    }

    /// Intern a Slotted E-Node under alpha-equivalence, returning its [`AppliedClass`].
    pub fn add_node(&mut self, node: SlottedENode) -> AppliedClass {
        let (canonical, rev_free) = canonicalize_slotted_node(&node);
        if let Some(&existing) = self.hashcons.get(&canonical) {
            return AppliedClass {
                class: existing,
                slot_map: rev_free,
            };
        }
        let cid = SlottedClassId(self.next_class);
        self.next_class += 1;
        let slots: Vec<SlotId> = rev_free.iter().map(|&(cs, _)| cs).collect();
        self.hashcons.insert(canonical.clone(), cid);
        self.class_nodes.insert(cid, vec![canonical]);
        self.class_slots.insert(cid, slots);
        AppliedClass {
            class: cid,
            slot_map: rev_free,
        }
    }

    /// Intern a Lean [`Expr`] (supporting `Const`, `App`, `Lam`, `ForallE`,
    /// `BVar`, `FVar`) directly into the Slotted E-Graph with automatic
    /// alpha-equivalence!
    pub fn add_expr(&mut self, expr: &Expr) -> AppliedClass {
        let mut next_slot = 1u32;
        let mut fvar_slots: BTreeMap<Name, SlotId> = BTreeMap::new();
        self.add_expr_rec(expr, &mut Vec::new(), &mut fvar_slots, &mut next_slot)
    }

    fn add_expr_rec(
        &mut self,
        expr: &Expr,
        bvar_stack: &mut Vec<SlotId>,
        fvar_slots: &mut BTreeMap<Name, SlotId>,
        next_slot: &mut u32,
    ) -> AppliedClass {
        match expr.node() {
            ExprNode::MData { expr: inner, .. } => {
                self.add_expr_rec(inner, bvar_stack, fvar_slots, next_slot)
            }
            ExprNode::BVar { idx } => {
                let slot = bvar_stack
                    .len()
                    .checked_sub(1 + (*idx as usize))
                    .and_then(|pos| bvar_stack.get(pos).copied())
                    .unwrap_or(SlotId(0x4000_0000 + *idx));
                self.add_node(SlottedENode::SlotVar(slot))
            }
            ExprNode::FVar { id } => {
                let slot = *fvar_slots.entry(id.0.clone()).or_insert_with(|| {
                    let s = SlotId(*next_slot);
                    *next_slot += 1;
                    s
                });
                self.add_node(SlottedENode::SlotVar(slot))
            }
            ExprNode::Const { name, .. } => self.add_node(SlottedENode::App {
                head: name.clone(),
                children: Vec::new(),
            }),
            ExprNode::App { .. } => {
                let mut args = Vec::new();
                let mut cur = expr;
                while let ExprNode::App { f, a } = cur.node() {
                    args.push(a);
                    cur = f;
                }
                args.reverse();
                let head_name = match cur.node() {
                    ExprNode::Const { name, .. } => name.clone(),
                    _ => Name::from_components(["@app"]),
                };
                let mut children = Vec::new();
                if !matches!(cur.node(), ExprNode::Const { .. }) {
                    children.push(self.add_expr_rec(cur, bvar_stack, fvar_slots, next_slot));
                }
                for a in args {
                    children.push(self.add_expr_rec(a, bvar_stack, fvar_slots, next_slot));
                }
                self.add_node(SlottedENode::App {
                    head: head_name,
                    children,
                })
            }
            ExprNode::Lam {
                binder_type,
                body,
                binder_info,
                ..
            } => {
                let ty = self.add_expr_rec(binder_type, bvar_stack, fvar_slots, next_slot);
                let bound = SlotId(*next_slot);
                *next_slot += 1;
                bvar_stack.push(bound);
                let body_cls = self.add_expr_rec(body, bvar_stack, fvar_slots, next_slot);
                bvar_stack.pop();
                let bi = match binder_info {
                    BinderInfo::Default => 0,
                    BinderInfo::Implicit => 1,
                    BinderInfo::StrictImplicit => 2,
                    BinderInfo::InstImplicit => 3,
                };
                self.add_node(SlottedENode::Lam {
                    binder_info: bi,
                    bound_slot: bound,
                    ty,
                    body: body_cls,
                })
            }
            ExprNode::ForallE {
                binder_type,
                body,
                binder_info,
                ..
            } => {
                let dom = self.add_expr_rec(binder_type, bvar_stack, fvar_slots, next_slot);
                let bound = SlotId(*next_slot);
                *next_slot += 1;
                bvar_stack.push(bound);
                let cod_cls = self.add_expr_rec(body, bvar_stack, fvar_slots, next_slot);
                bvar_stack.pop();
                let bi = match binder_info {
                    BinderInfo::Default => 0,
                    BinderInfo::Implicit => 1,
                    BinderInfo::StrictImplicit => 2,
                    BinderInfo::InstImplicit => 3,
                };
                self.add_node(SlottedENode::Forall {
                    binder_info: bi,
                    bound_slot: bound,
                    dom,
                    cod: cod_cls,
                })
            }
            _ => self.add_node(SlottedENode::App {
                head: Name::from_components(["@opaque"]),
                children: Vec::new(),
            }),
        }
    }

    /// Merge `a` and `b` strictly within `color` under `rule`, then run colored
    /// congruence closure inside `color` ONLY (never polluting `BASE` or siblings!).
    pub fn union_in_color(
        &mut self,
        color: ColorId,
        a: SlottedClassId,
        b: SlottedClassId,
        rule: Name,
    ) -> bool {
        if !self.colors.contains_key(&color) {
            return false;
        }
        let merged = self.raw_union_in_color(color, a, b, rule);
        if merged {
            self.rebuild_congruence_in_color(color);
        }
        merged
    }

    fn raw_union_in_color(
        &mut self,
        color: ColorId,
        a: SlottedClassId,
        b: SlottedClassId,
        rule: Name,
    ) -> bool {
        let ra = self.find_in_color(color, a);
        let rb = self.find_in_color(color, b);
        if ra == rb {
            return false;
        }
        let (root, child) = if ra.0 < rb.0 { (ra, rb) } else { (rb, ra) };
        if let Some(layer) = self.colors.get_mut(&color) {
            layer.uf_parent.insert(child, root);
            layer.edges.push(ColoredProofStep {
                from: a,
                to: b,
                rule,
                color,
            });
            true
        } else {
            false
        }
    }

    fn canonicalize_node_in_color(&self, color: ColorId, node: &SlottedENode) -> SlottedENode {
        let remap = |ac: &AppliedClass| AppliedClass {
            class: self.find_in_color(color, ac.class),
            slot_map: ac.slot_map.clone(),
        };
        let rewritten = match node {
            SlottedENode::SlotVar(s) => SlottedENode::SlotVar(*s),
            SlottedENode::App { head, children } => SlottedENode::App {
                head: head.clone(),
                children: children.iter().map(remap).collect(),
            },
            SlottedENode::Lam {
                binder_info,
                bound_slot,
                ty,
                body,
            } => SlottedENode::Lam {
                binder_info: *binder_info,
                bound_slot: *bound_slot,
                ty: remap(ty),
                body: remap(body),
            },
            SlottedENode::Forall {
                binder_info,
                bound_slot,
                dom,
                cod,
            } => SlottedENode::Forall {
                binder_info: *binder_info,
                bound_slot: *bound_slot,
                dom: remap(dom),
                cod: remap(cod),
            },
        };
        canonicalize_slotted_node(&rewritten).0
    }

    /// Bounded congruence-closure fixpoint strictly scoped to `color`.
    fn rebuild_congruence_in_color(&mut self, color: ColorId) {
        let cong_rule = Name::from_components(["congr"]);
        for _ in 0..64 {
            let mut seen: BTreeMap<SlottedENode, SlottedClassId> = BTreeMap::new();
            let mut pending: Vec<(SlottedClassId, SlottedClassId)> = Vec::new();
            for (&cid, nodes) in &self.class_nodes {
                for node in nodes {
                    let key = self.canonicalize_node_in_color(color, node);
                    if let Some(&prev_cid) = seen.get(&key) {
                        if self.find_in_color(color, prev_cid) != self.find_in_color(color, cid) {
                            pending.push((prev_cid, cid));
                        }
                    } else {
                        seen.insert(key, cid);
                    }
                }
            }
            if pending.is_empty() {
                break;
            }
            let mut any = false;
            for (x, y) in pending {
                if self.raw_union_in_color(color, x, y, cong_rule.clone()) {
                    any = true;
                }
            }
            if !any {
                break;
            }
        }
    }

    /// Whether `a` and `b` are provably equal within assumption `color`.
    pub fn are_equal_in_color(&self, color: ColorId, a: SlottedClassId, b: SlottedClassId) -> bool {
        self.find_in_color(color, a) == self.find_in_color(color, b)
    }

    /// Extract a shortest color-scoped proof chain from `start` to `end` using
    /// ONLY justification edges in `ancestor_colors(target_color)`.
    pub fn extract_colored_proof(
        &self,
        target_color: ColorId,
        start: SlottedClassId,
        end: SlottedClassId,
    ) -> Option<ColoredEqualityProof> {
        if !self.are_equal_in_color(target_color, start, end) {
            return None;
        }
        if start == end {
            return Some(ColoredEqualityProof {
                target_color,
                start,
                end,
                steps: Vec::new(),
            });
        }
        let allowed = self.ancestor_colors(target_color);
        let mut adj: BTreeMap<SlottedClassId, Vec<ColoredProofStep>> = BTreeMap::new();
        for &c in &allowed {
            if let Some(layer) = self.colors.get(&c) {
                for edge in &layer.edges {
                    adj.entry(edge.from).or_default().push(edge.clone());
                    adj.entry(edge.to).or_default().push(ColoredProofStep {
                        from: edge.to,
                        to: edge.from,
                        rule: edge.rule.clone(),
                        color: edge.color,
                    });
                }
            }
        }

        let mut visited: BTreeSet<SlottedClassId> = BTreeSet::new();
        let mut parent_step: BTreeMap<SlottedClassId, ColoredProofStep> = BTreeMap::new();
        let mut queue = VecDeque::new();
        visited.insert(start);
        queue.push_back(start);

        while let Some(cur) = queue.pop_front() {
            if cur == end {
                break;
            }
            if let Some(neighbors) = adj.get(&cur) {
                for step in neighbors {
                    if visited.insert(step.to) {
                        parent_step.insert(step.to, step.clone());
                        queue.push_back(step.to);
                    }
                }
            }
        }

        if !visited.contains(&end) {
            return None;
        }
        let mut steps = Vec::new();
        let mut cur = end;
        while cur != start {
            let st = parent_step.get(&cur)?.clone();
            cur = st.from;
            steps.push(st);
        }
        steps.reverse();
        Some(ColoredEqualityProof {
            target_color,
            start,
            end,
            steps,
        })
    }

    /// Checks that `proof` is a contiguous chain from `start` to `end` whose every
    /// step is an edge of this graph in a color of `ancestor_colors(proof.target_color)`,
    /// so a tampered step or one from another color is refused. The edges themselves
    /// are this graph's own word: nothing here proves a `congr` edge, and the answer
    /// is only ever a hint about which rules to try (FL-INV-06).
    // FLN-FL-INV-06-CERTIFICATE-BOUNDARY: colored-egraph-proof-check
    pub fn verify_colored_proof(
        &self,
        proof: &ColoredEqualityProof,
    ) -> Result<(), ColoredProofError> {
        let allowed = self.ancestor_colors(proof.target_color);
        let mut cur = proof.start;
        for (idx, step) in proof.steps.iter().enumerate() {
            if step.from != cur {
                return Err(ColoredProofError::BrokenChain { step_index: idx });
            }
            if !allowed.contains(&step.color) {
                return Err(ColoredProofError::ColorLeak {
                    step_index: idx,
                    step_color: step.color,
                    target_color: proof.target_color,
                });
            }
            let exists = self.colors.get(&step.color).is_some_and(|layer| {
                layer.edges.iter().any(|e| {
                    e.rule == step.rule
                        && ((e.from == step.from && e.to == step.to)
                            || (e.from == step.to && e.to == step.from))
                })
            });
            if !exists {
                return Err(ColoredProofError::UnknownEdge { step_index: idx });
            }
            cur = step.to;
        }
        if cur != proof.end {
            return Err(ColoredProofError::EndpointMismatch);
        }
        Ok(())
    }
}
