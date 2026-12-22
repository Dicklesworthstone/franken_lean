//! Hierarchical names with the Reference-observable hash (plan §1.1, §21).
//!
//! Semantics anchor: `Name` in vendor/lean4-src/src/Init/Prelude.lean:4693-4718 —
//! `anonymous | str (pre : Name) (str : String) | num (pre : Name) (i : Nat)` with the
//! `@[computed_field] hash`:
//!
//! ```text
//! | .anonymous => 1723
//! | .str p s   => mixHash p.hash s.hash
//! | .num p v   => mixHash p.hash (if v < UInt64.size then v else 17)
//! ```
//!
//! The hash is stored at construction exactly as upstream stores its computed field, so
//! `hash` is O(1) and observably identical. Macro-scope decoration (Vellum) rides the
//! ordinary `num`/`str` constructors per upstream convention; fln-syntax owns those
//! conventions — this type only guarantees the substrate observables.

pub mod identifier;

use std::sync::Arc;

use crate::lean_hash::{mix_hash, string_hash};

/// Hash of `Name.anonymous` (Prelude:4714).
const ANONYMOUS_HASH: u64 = 1723;
/// `num` component fallback when the literal exceeds `UInt64.size` (Prelude:4717).
const NUM_OVERFLOW_HASH: u64 = 17;

/// The component that marks a hygienic name (`Name.hasMacroScopes`, Prelude:5599).
/// The grammar is `<name>._@.(<module>.<scopes>)*.<mainModule>._hyg.<scopes>`.
const MACRO_SCOPES_MARKER: &str = "_hyg";
/// The component that separates the original name from its hygienic decoration
/// (`eraseMacroScopesAux`, Prelude:5604).
const MACRO_SCOPES_SEPARATOR: &str = "_@";

/// A hierarchical name. Immutable and cheaply clonable; component sharing mirrors the
/// upstream persistent structure (a name is its parent plus one component).
///
/// Stored as `Option<Arc<NameNode>>` (8 bytes via null-pointer niche) so every
/// `ExprNode` binder/const/proj name stays pointer-sized.
#[derive(Clone)]
pub struct Name(Option<Arc<NameNode>>);

struct NameNode {
    pre: Name,
    hash: u64,
    kind: NameKind,
}

enum NameKind {
    Str(Box<str>),
    Num {
        component: u64,
        /// `true` when the source literal exceeded `u64` — upstream `Nat` is unbounded and
        /// such names hash with the 17 fallback; we preserve the observable and record the
        /// saturation honestly rather than silently wrapping.
        overflowed: bool,
    },
}

/// Tag-only mirror of the 3-constructor `Name` enum so `std::hash::Hash` writes
/// the exact same discriminant sequence as derived `Hash`.
enum NameHashTag {
    Anonymous,
    Str,
    Num,
}

enum NameDebugTask<'a> {
    Name(&'a Name, usize),
    Node(Option<&'a NameNode>, usize),
    StrNode(&'a NameNode, &'a str, usize),
    NumNode(&'a NameNode, u64, bool, usize),
    Text(&'static str),
    Indent(usize),
    Str(&'a str),
    U64(u64),
    Bool(bool),
}

impl Name {
    /// `Name.anonymous`.
    pub const fn anonymous() -> Name {
        Name(None)
    }

    /// `Name.str pre s`.
    pub fn str(pre: Name, component: impl Into<String>) -> Name {
        let component: Box<str> = component.into().into_boxed_str();
        let hash = mix_hash(pre.hash(), string_hash(&component));
        Name(Some(Arc::new(NameNode {
            pre,
            hash,
            kind: NameKind::Str(component),
        })))
    }

    /// `Name.num pre v` for a component that fits `u64` (every name the toolchain
    /// itself generates does).
    pub fn num(pre: Name, component: u64) -> Name {
        let hash = mix_hash(pre.hash(), component);
        Name(Some(Arc::new(NameNode {
            pre,
            hash,
            kind: NameKind::Num {
                component,
                overflowed: false,
            },
        })))
    }

    /// `Name.num pre v` where `v >= UInt64.size` (decoded from source or artifacts):
    /// hashes with the upstream overflow constant 17. The saturated component value is
    /// retained for display; `component_overflowed` reports the loss.
    pub fn num_overflowing(pre: Name, saturated: u64) -> Name {
        let hash = mix_hash(pre.hash(), NUM_OVERFLOW_HASH);
        Name(Some(Arc::new(NameNode {
            pre,
            hash,
            kind: NameKind::Num {
                component: saturated,
                overflowed: true,
            },
        })))
    }

    /// The Reference-observable hash (`Name.hash`), O(1).
    pub fn hash(&self) -> u64 {
        match &self.0 {
            None => ANONYMOUS_HASH,
            Some(node) => node.hash,
        }
    }

    pub fn is_anonymous(&self) -> bool {
        self.0.is_none()
    }

    /// The parent prefix (`Name.getPrefix`); `anonymous` is its own prefix.
    pub fn parent(&self) -> Name {
        match &self.0 {
            None => Name::anonymous(),
            Some(node) => node.pre.clone(),
        }
    }

    /// Borrow the parent prefix without cloning its `Arc` (`None` iff anonymous).
    pub fn parent_ref(&self) -> Option<&Name> {
        self.0.as_deref().map(|node| &node.pre)
    }

    /// `true` iff the leaf is a `.num` whose literal exceeded `u64` and fell back to 17.
    pub fn component_overflowed(&self) -> bool {
        matches!(
            self.0.as_deref(),
            Some(NameNode {
                kind: NameKind::Num {
                    overflowed: true,
                    ..
                },
                ..
            })
        )
    }

    /// Borrowed view of the leaf component — the structural access canonical codecs
    /// (fln-hash) and serialization layers use without cloning strings.
    pub fn leaf_view(&self) -> LeafView<'_> {
        match self.0.as_deref() {
            None => LeafView::Anonymous,
            Some(NameNode {
                kind: NameKind::Str(s),
                ..
            }) => LeafView::Str(s),
            Some(NameNode {
                kind: NameKind::Num { component, .. },
                ..
            }) => LeafView::Num(*component),
        }
    }

    /// Build `a.b.c`-style names from string components (test/tooling convenience).
    pub fn from_components<'a>(components: impl IntoIterator<Item = &'a str>) -> Name {
        components.into_iter().fold(Name::anonymous(), Name::str)
    }

    /// `Name.appendCore` (Init/Prelude.lean:4796-4799): graft `other`'s components
    /// onto `self`, with no regard for macro scopes.
    ///
    /// Upstream recurses down `other`; this walks it onto a heap vector first, for
    /// the reason every traversal in this file is iterative (bead
    /// franken_lean-p8a.1): a name's component chain is unbounded and attacker-
    /// reachable, and a recursive walk of a deep one aborts the process.
    pub fn append_core(&self, other: &Name) -> Name {
        let mut components: Vec<&NameNode> = Vec::new();
        let mut cursor = other.0.as_deref();
        while let Some(node) = cursor {
            components.push(node);
            cursor = node.pre.0.as_deref();
        }
        let mut out = self.clone();
        // Root-to-leaf, so `a` ++ `b.c` is `a.b.c` and not `a.c.b`.
        for node in components.into_iter().rev() {
            out = match &node.kind {
                NameKind::Str(s) => Name::str(out, s.as_ref()),
                NameKind::Num {
                    component,
                    overflowed: true,
                } => Name::num_overflowing(out, *component),
                NameKind::Num {
                    component,
                    overflowed: false,
                } => Name::num(out, *component),
            };
        }
        out
    }

    /// `Name.hasMacroScopes` (Init/Prelude.lean:5598-5601): a hygienic name ends in
    /// `_hyg` followed by numeric scopes, so the check walks the numeric tail and
    /// then tests the first string component it meets.
    pub fn has_macro_scopes(&self) -> bool {
        let mut cursor = self.0.as_deref();
        while let Some(node) = cursor {
            match &node.kind {
                NameKind::Str(s) => return s.as_ref() == MACRO_SCOPES_MARKER,
                NameKind::Num { .. } => cursor = node.pre.0.as_deref(),
            }
        }
        false
    }

    /// `eraseMacroScopesAux` (Init/Prelude.lean:5603-5608): walk toward the root
    /// until the `_@` separator, and return what preceded it.
    fn erase_macro_scopes_aux(&self) -> Name {
        let mut cursor = self.0.as_deref();
        while let Some(node) = cursor {
            match &node.kind {
                NameKind::Str(s) => {
                    if s.as_ref() == MACRO_SCOPES_SEPARATOR {
                        return node.pre.clone();
                    }
                    cursor = node.pre.0.as_deref();
                }
                NameKind::Num { .. } => cursor = node.pre.0.as_deref(),
            }
        }
        Name::anonymous()
    }

    /// `Name.eraseMacroScopes` (Init/Prelude.lean:5610-5615). A name without macro
    /// scopes is returned unchanged, sharing its nodes.
    pub fn erase_macro_scopes(&self) -> Name {
        if self.has_macro_scopes() {
            self.erase_macro_scopes_aux()
        } else {
            self.clone()
        }
    }

    /// `Name.simpMacroScopes` (Init/Prelude.lean:5617-5625): keep the numeric tail
    /// that distinguishes binder names, erase the hygienic decoration under it.
    /// Used for binder names that must be readable but need not be unique.
    pub fn simp_macro_scopes(&self) -> Name {
        if !self.has_macro_scopes() {
            return self.clone();
        }
        // `simpMacroScopesAux` rebuilds `.num` components on top of the erased
        // prefix; collect them leaf-first, then replay them root-first.
        let mut numeric: Vec<(u64, bool)> = Vec::new();
        let mut cursor = self;
        let base = loop {
            match cursor.0.as_deref() {
                Some(NameNode {
                    pre,
                    kind:
                        NameKind::Num {
                            component,
                            overflowed,
                        },
                    ..
                }) => {
                    numeric.push((*component, *overflowed));
                    cursor = pre;
                }
                _ => break cursor.erase_macro_scopes_aux(),
            }
        };
        let mut out = base;
        for (component, overflowed) in numeric.iter().rev() {
            out = if *overflowed {
                Name::num_overflowing(out, *component)
            } else {
                Name::num(out, *component)
            };
        }
        out
    }

    /// Dot-rendered form; anonymous renders as `[anonymous]` (upstream convention).
    pub fn to_display_string(&self) -> String {
        let mut chain = Vec::new();
        let mut cursor = self.0.as_deref();
        while let Some(node) = cursor {
            chain.push(node);
            cursor = node.pre.0.as_deref();
        }
        let mut out = String::new();
        for node in chain.into_iter().rev() {
            if !out.is_empty() {
                out.push('.');
            }
            match &node.kind {
                NameKind::Str(s) => out.push_str(s),
                NameKind::Num { component, .. } => out.push_str(&component.to_string()),
            }
        }
        if out.is_empty() {
            "[anonymous]".to_string()
        } else {
            out
        }
    }
}

impl std::fmt::Debug for Name {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let pretty = formatter.alternate();
        let mut tasks = vec![NameDebugTask::Name(self, 0)];

        while let Some(task) = tasks.pop() {
            match task {
                NameDebugTask::Name(name, indent) if pretty => {
                    tasks.push(NameDebugTask::Text(")"));
                    tasks.push(NameDebugTask::Indent(indent));
                    tasks.push(NameDebugTask::Text(",\n"));
                    tasks.push(NameDebugTask::Node(name.0.as_deref(), indent + 1));
                    tasks.push(NameDebugTask::Indent(indent + 1));
                    tasks.push(NameDebugTask::Text("Name(\n"));
                }
                NameDebugTask::Name(name, indent) => {
                    tasks.push(NameDebugTask::Text(")"));
                    tasks.push(NameDebugTask::Node(name.0.as_deref(), indent));
                    tasks.push(NameDebugTask::Text("Name("));
                }
                NameDebugTask::Node(None, _) => {
                    formatter.write_str("Anonymous")?;
                }
                NameDebugTask::Node(
                    Some(
                        node @ NameNode {
                            kind: NameKind::Str(s),
                            ..
                        },
                    ),
                    indent,
                ) if pretty => {
                    tasks.push(NameDebugTask::Text(")"));
                    tasks.push(NameDebugTask::Indent(indent));
                    tasks.push(NameDebugTask::Text(",\n"));
                    tasks.push(NameDebugTask::StrNode(node, s, indent + 1));
                    tasks.push(NameDebugTask::Indent(indent + 1));
                    tasks.push(NameDebugTask::Text("Str(\n"));
                }
                NameDebugTask::Node(
                    Some(
                        node @ NameNode {
                            kind: NameKind::Str(s),
                            ..
                        },
                    ),
                    indent,
                ) => {
                    tasks.push(NameDebugTask::Text(")"));
                    tasks.push(NameDebugTask::StrNode(node, s, indent));
                    tasks.push(NameDebugTask::Text("Str("));
                }
                NameDebugTask::Node(
                    Some(
                        node @ NameNode {
                            kind:
                                NameKind::Num {
                                    component,
                                    overflowed,
                                },
                            ..
                        },
                    ),
                    indent,
                ) if pretty => {
                    tasks.push(NameDebugTask::Text(")"));
                    tasks.push(NameDebugTask::Indent(indent));
                    tasks.push(NameDebugTask::Text(",\n"));
                    tasks.push(NameDebugTask::NumNode(
                        node,
                        *component,
                        *overflowed,
                        indent + 1,
                    ));
                    tasks.push(NameDebugTask::Indent(indent + 1));
                    tasks.push(NameDebugTask::Text("Num(\n"));
                }
                NameDebugTask::Node(
                    Some(
                        node @ NameNode {
                            kind:
                                NameKind::Num {
                                    component,
                                    overflowed,
                                },
                            ..
                        },
                    ),
                    indent,
                ) => {
                    tasks.push(NameDebugTask::Text(")"));
                    tasks.push(NameDebugTask::NumNode(
                        node,
                        *component,
                        *overflowed,
                        indent,
                    ));
                    tasks.push(NameDebugTask::Text("Num("));
                }
                NameDebugTask::StrNode(node, component, indent) if pretty => {
                    tasks.push(NameDebugTask::Text("}"));
                    tasks.push(NameDebugTask::Indent(indent));
                    tasks.push(NameDebugTask::Text(",\n"));
                    tasks.push(NameDebugTask::U64(node.hash));
                    tasks.push(NameDebugTask::Text("hash: "));
                    tasks.push(NameDebugTask::Indent(indent + 1));
                    tasks.push(NameDebugTask::Text(",\n"));
                    tasks.push(NameDebugTask::Str(component));
                    tasks.push(NameDebugTask::Text("component: "));
                    tasks.push(NameDebugTask::Indent(indent + 1));
                    tasks.push(NameDebugTask::Text(",\n"));
                    tasks.push(NameDebugTask::Name(&node.pre, indent + 1));
                    tasks.push(NameDebugTask::Text("pre: "));
                    tasks.push(NameDebugTask::Indent(indent + 1));
                    tasks.push(NameDebugTask::Text("StrNode {\n"));
                }
                NameDebugTask::StrNode(node, component, _) => {
                    tasks.push(NameDebugTask::Text(" }"));
                    tasks.push(NameDebugTask::U64(node.hash));
                    tasks.push(NameDebugTask::Text(", hash: "));
                    tasks.push(NameDebugTask::Str(component));
                    tasks.push(NameDebugTask::Text(", component: "));
                    tasks.push(NameDebugTask::Name(&node.pre, 0));
                    tasks.push(NameDebugTask::Text("StrNode { pre: "));
                }
                NameDebugTask::NumNode(node, component, overflowed, indent) if pretty => {
                    tasks.push(NameDebugTask::Text("}"));
                    tasks.push(NameDebugTask::Indent(indent));
                    tasks.push(NameDebugTask::Text(",\n"));
                    tasks.push(NameDebugTask::U64(node.hash));
                    tasks.push(NameDebugTask::Text("hash: "));
                    tasks.push(NameDebugTask::Indent(indent + 1));
                    tasks.push(NameDebugTask::Text(",\n"));
                    tasks.push(NameDebugTask::Bool(overflowed));
                    tasks.push(NameDebugTask::Text("overflowed: "));
                    tasks.push(NameDebugTask::Indent(indent + 1));
                    tasks.push(NameDebugTask::Text(",\n"));
                    tasks.push(NameDebugTask::U64(component));
                    tasks.push(NameDebugTask::Text("component: "));
                    tasks.push(NameDebugTask::Indent(indent + 1));
                    tasks.push(NameDebugTask::Text(",\n"));
                    tasks.push(NameDebugTask::Name(&node.pre, indent + 1));
                    tasks.push(NameDebugTask::Text("pre: "));
                    tasks.push(NameDebugTask::Indent(indent + 1));
                    tasks.push(NameDebugTask::Text("NumNode {\n"));
                }
                NameDebugTask::NumNode(node, component, overflowed, _) => {
                    tasks.push(NameDebugTask::Text(" }"));
                    tasks.push(NameDebugTask::U64(node.hash));
                    tasks.push(NameDebugTask::Text(", hash: "));
                    tasks.push(NameDebugTask::Bool(overflowed));
                    tasks.push(NameDebugTask::Text(", overflowed: "));
                    tasks.push(NameDebugTask::U64(component));
                    tasks.push(NameDebugTask::Text(", component: "));
                    tasks.push(NameDebugTask::Name(&node.pre, 0));
                    tasks.push(NameDebugTask::Text("NumNode { pre: "));
                }
                NameDebugTask::Text(text) => formatter.write_str(text)?,
                NameDebugTask::Indent(indent) => {
                    for _ in 0..indent {
                        formatter.write_str("    ")?;
                    }
                }
                NameDebugTask::Str(value) => std::fmt::Debug::fmt(&value, formatter)?,
                NameDebugTask::U64(value) => std::fmt::Debug::fmt(&value, formatter)?,
                NameDebugTask::Bool(value) => std::fmt::Debug::fmt(&value, formatter)?,
            }
        }

        Ok(())
    }
}

impl PartialEq for Name {
    fn eq(&self, other: &Self) -> bool {
        let mut left = &self.0;
        let mut right = &other.0;

        loop {
            match (left, right) {
                (None, None) => return true,
                (Some(a), Some(b)) => {
                    if Arc::ptr_eq(a, b) {
                        return true;
                    }
                    if a.hash != b.hash {
                        return false;
                    }
                    match (&a.kind, &b.kind) {
                        (NameKind::Str(sa), NameKind::Str(sb)) => {
                            if sa != sb {
                                return false;
                            }
                        }
                        (
                            NameKind::Num {
                                component: ca,
                                overflowed: oa,
                            },
                            NameKind::Num {
                                component: cb,
                                overflowed: ob,
                            },
                        ) => {
                            if ca != cb || oa != ob {
                                return false;
                            }
                        }
                        _ => return false,
                    }
                    left = &a.pre.0;
                    right = &b.pre.0;
                }
                _ => return false,
            }
        }
    }
}

impl Eq for Name {}

impl std::hash::Hash for Name {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        // Walk root-to-Anonymous hashing discriminants on the way down and
        // component payloads on the way back up — bit-identical to derived
        // `Hash`, with zero heap allocation for names of depth <= 32.
        const INLINE_CAP: usize = 32;
        let mut inline: [Option<&NameNode>; INLINE_CAP] = [None; INLINE_CAP];
        let mut inline_len = 0usize;
        let mut overflow: Vec<&NameNode> = Vec::new();
        let mut cur = self.0.as_deref();
        loop {
            match cur {
                None => {
                    std::hash::Hash::hash(&std::mem::discriminant(&NameHashTag::Anonymous), state);
                    break;
                }
                Some(node) => {
                    let tag = match &node.kind {
                        NameKind::Str(_) => NameHashTag::Str,
                        NameKind::Num { .. } => NameHashTag::Num,
                    };
                    std::hash::Hash::hash(&std::mem::discriminant(&tag), state);
                    if inline_len < INLINE_CAP {
                        inline[inline_len] = Some(node);
                        inline_len += 1;
                    } else {
                        overflow.push(node);
                    }
                    cur = node.pre.0.as_deref();
                }
            }
        }
        let mut hash_node = |node: &NameNode| match &node.kind {
            NameKind::Str(component) => {
                std::hash::Hash::hash(component.as_ref(), state);
                std::hash::Hash::hash(&node.hash, state);
            }
            NameKind::Num {
                component,
                overflowed,
            } => {
                std::hash::Hash::hash(component, state);
                std::hash::Hash::hash(overflowed, state);
                std::hash::Hash::hash(&node.hash, state);
            }
        };
        while let Some(node) = overflow.pop() {
            hash_node(node);
        }
        while inline_len > 0 {
            inline_len -= 1;
            if let Some(node) = inline[inline_len] {
                hash_node(node);
            }
        }
    }
}

#[cold]
#[inline(never)]
fn drop_unique_name_tail(mut tail: Arc<NameNode>) {
    let mut drained = 1usize;
    loop {
        let Some(NameNode { mut pre, .. }) = Arc::into_inner(tail) else {
            break;
        };
        drained += 1;
        if drained.is_multiple_of(4096) {
            std::thread::yield_now();
        }
        let Some(next) = pre.0.take() else {
            break;
        };
        tail = next;
    }
}

impl Drop for Name {
    #[inline]
    fn drop(&mut self) {
        let Some(node) = self.0.take() else {
            return;
        };
        if let Some(NameNode { mut pre, .. }) = Arc::into_inner(node)
            && let Some(tail) = pre.0.take()
        {
            drop_unique_name_tail(tail);
        }
    }
}

impl Default for Name {
    fn default() -> Name {
        Name::anonymous()
    }
}

/// Borrowed leaf-component view (see [`Name::leaf_view`]). An overflowed `num`
/// component still reports [`Name::component_overflowed`] separately.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LeafView<'a> {
    Anonymous,
    Str(&'a str),
    Num(u64),
}

/// `Name.cmp` (vendor: src/Lean/Data/Name.lean:67-81) IS this type's `Ord`:
/// `anonymous` is least; equal leaf constructors compare their prefixes first and
/// then their components, while different leaf constructors order `num` before
/// `str` immediately. String components compare byte-wise, which equals Lean's
/// codepoint-lexicographic `compare` because UTF-8 is order-preserving. `Name.lt`
/// is `<` via this order. The hash-first `quickCmp` order is deliberately separate
/// — see [`Name::quick_cmp`].
impl Ord for Name {
    fn cmp(&self, other: &Name) -> std::cmp::Ordering {
        use std::cmp::Ordering;

        // Fold the return path into one ordering. For matching constructors
        // cmp = prefix.then(component), so each step *prepends* to the suffix.
        // A constructor mismatch decides immediately, regardless of the suffix.
        const MAX_EAGER_BYTES: usize = 64;
        let mut suffix = Ordering::Equal;
        let mut left = &self.0;
        let mut right = &other.0;
        loop {
            let (a, b) = match (left, right) {
                (None, None) => return suffix,
                (None, Some(_)) => return Ordering::Less,
                (Some(_), None) => return Ordering::Greater,
                (Some(a), Some(b)) if Arc::ptr_eq(a, b) => return suffix,
                (Some(a), Some(b)) => (a, b),
            };
            match (&a.kind, &b.kind) {
                (NameKind::Num { .. }, NameKind::Str(_)) => return Ordering::Less,
                (NameKind::Str(_), NameKind::Num { .. }) => return Ordering::Greater,
                (
                    NameKind::Num {
                        component: ca,
                        overflowed: oa,
                    },
                    NameKind::Num {
                        component: cb,
                        overflowed: ob,
                    },
                ) => suffix = (ca, oa).cmp(&(cb, ob)).then(suffix),
                (NameKind::Str(sa), NameKind::Str(sb)) => {
                    // Different hashes prove the prefix will decide. Matching
                    // hashes prove nothing, so always check that prefix.
                    if a.pre.hash() == b.pre.hash() {
                        if sa.len().min(sb.len()) > MAX_EAGER_BYTES {
                            return a
                                .pre
                                .cmp_deferred(&b.pre)
                                .then_with(|| sa.cmp(sb))
                                .then(suffix);
                        }
                        suffix = sa.cmp(sb).then(suffix);
                    }
                }
            }
            left = &a.pre.0;
            right = &b.pre.0;
        }
    }
}

impl Name {
    // For unbounded string comparisons, defer payloads until their prefixes
    // tie. Even colliding prefixes cannot force a scan of a huge suffix.
    #[cold]
    fn cmp_deferred(&self, other: &Name) -> std::cmp::Ordering {
        use std::cmp::Ordering;

        const INLINE_CAP: usize = 16;
        let mut left = &self.0;
        let mut right = &other.0;
        let mut inline_pairs: [Option<(&NameNode, &NameNode)>; INLINE_CAP] = [None; INLINE_CAP];
        let mut inline_len = 0usize;
        let mut overflow_pairs: Vec<(&NameNode, &NameNode)> = Vec::new();
        loop {
            match (left, right) {
                (None, None) => break,
                (None, Some(_)) => return Ordering::Less,
                (Some(_), None) => return Ordering::Greater,
                (Some(a), Some(b)) => {
                    if Arc::ptr_eq(a, b) {
                        break;
                    }
                    match (&a.kind, &b.kind) {
                        (NameKind::Num { .. }, NameKind::Str(_)) => return Ordering::Less,
                        (NameKind::Str(_), NameKind::Num { .. }) => return Ordering::Greater,
                        _ => {
                            if inline_len < INLINE_CAP {
                                inline_pairs[inline_len] = Some((a.as_ref(), b.as_ref()));
                                inline_len += 1;
                            } else {
                                overflow_pairs.push((a.as_ref(), b.as_ref()));
                            }
                            left = &a.pre.0;
                            right = &b.pre.0;
                        }
                    }
                }
            }
        }

        let cmp_pair = |(a, b): (&NameNode, &NameNode)| match (&a.kind, &b.kind) {
            (
                NameKind::Num {
                    component: ca,
                    overflowed: oa,
                },
                NameKind::Num {
                    component: cb,
                    overflowed: ob,
                },
            ) => (ca, oa).cmp(&(cb, ob)),
            (NameKind::Str(sa), NameKind::Str(sb)) => sa.cmp(sb),
            _ => unreachable!("the descent records only equal constructors"),
        };

        for &pair in overflow_pairs.iter().rev() {
            let order = cmp_pair(pair);
            if order != Ordering::Equal {
                return order;
            }
        }
        for pair in inline_pairs[..inline_len].iter().rev().flatten() {
            let order = cmp_pair(*pair);
            if order != Ordering::Equal {
                return order;
            }
        }

        Ordering::Equal
    }
}

impl PartialOrd for Name {
    fn partial_cmp(&self, other: &Name) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Name {
    /// `Name.quickCmpAux` (Name.lean:85-98): leaf component first, then the prefix —
    /// deliberately NOT the same total order as [`Name::cmp`].
    fn quick_cmp_aux(&self, other: &Name) -> std::cmp::Ordering {
        use std::cmp::Ordering;

        let mut left = &self.0;
        let mut right = &other.0;
        loop {
            match (left, right) {
                (None, None) => return Ordering::Equal,
                (None, Some(_)) => return Ordering::Less,
                (Some(_), None) => return Ordering::Greater,
                (Some(a), Some(b)) => {
                    if Arc::ptr_eq(a, b) {
                        return Ordering::Equal;
                    }
                    let order = match (&a.kind, &b.kind) {
                        (
                            NameKind::Num {
                                component: ca,
                                overflowed: oa,
                            },
                            NameKind::Num {
                                component: cb,
                                overflowed: ob,
                            },
                        ) => (ca, oa).cmp(&(cb, ob)),
                        (NameKind::Num { .. }, NameKind::Str(_)) => return Ordering::Less,
                        (NameKind::Str(_), NameKind::Num { .. }) => return Ordering::Greater,
                        (NameKind::Str(sa), NameKind::Str(sb)) => sa.cmp(sb),
                    };
                    if order != Ordering::Equal {
                        return order;
                    }
                    left = &a.pre.0;
                    right = &b.pre.0;
                }
            }
        }
    }

    /// `Name.quickCmp` (Name.lean:107-110): stored-hash comparison first, structural
    /// tiebreak via [`Name::quick_cmp_aux`]. The order every upstream `NameMap`/
    /// `NameSet`-class container observes.
    pub fn quick_cmp(&self, other: &Name) -> std::cmp::Ordering {
        self.hash()
            .cmp(&other.hash())
            .then_with(|| self.quick_cmp_aux(other))
    }

    /// `Name.quickLt`.
    pub fn quick_lt(&self, other: &Name) -> bool {
        self.quick_cmp(other) == std::cmp::Ordering::Less
    }
}

/// Pure macro-scope identities shared by syntax expansion and native VM rows.
/// Keeping these Name operations here avoids coupling the VM to parser/source
/// machinery. The syntax hygiene facade reexports this same implementation.
pub mod hygiene {
    use super::{LeafView, Name};

    const MACRO_SCOPES_MARKER: &str = "_hyg";
    const MACRO_SCOPES_SEPARATOR: &str = "_@";

    /// The Reference's `MacroScope := Nat`, bounded by the Native Name substrate.
    pub type MacroScope = u64;

    /// Scope zero is reserved by the Reference; the first frontend scope is one.
    pub const RESERVED_MACRO_SCOPE: MacroScope = 0;
    pub const FIRST_FRONTEND_MACRO_SCOPE: MacroScope = 1;

    #[derive(Debug, Clone, PartialEq, Eq)]
    enum NameComponent {
        Str(String),
        Num { value: u64, overflowed: bool },
    }

    fn name_components(name: &Name) -> Vec<NameComponent> {
        let mut components = Vec::new();
        let mut cursor = name.clone();
        while !cursor.is_anonymous() {
            let component = match cursor.leaf_view() {
                LeafView::Anonymous => break,
                LeafView::Str(value) => NameComponent::Str(value.to_string()),
                LeafView::Num(value) => NameComponent::Num {
                    value,
                    overflowed: cursor.component_overflowed(),
                },
            };
            components.push(component);
            cursor = cursor.parent();
        }
        components.reverse();
        components
    }

    fn name_from_components(components: &[NameComponent]) -> Name {
        let mut name = Name::anonymous();
        for component in components {
            name = match component {
                NameComponent::Str(value) => Name::str(name, value),
                NameComponent::Num {
                    value,
                    overflowed: false,
                } => Name::num(name, *value),
                NameComponent::Num {
                    value,
                    overflowed: true,
                } => Name::num_overflowing(name, *value),
            };
        }
        name
    }

    /// A parsed hygienic name, exactly matching the pinned Reference's four fields.
    #[derive(Debug, Clone, PartialEq, Eq)]
    pub struct MacroScopesView {
        /// The original name before any macro scope was attached.
        pub name: Name,
        /// Imported context/scope components accumulated across context changes.
        pub imported: Name,
        /// The globally unique current quotation context.
        pub context: Name,
        /// Current-context scopes in root-to-leaf order.
        pub scopes: Vec<MacroScope>,
    }

    impl MacroScopesView {
        /// The Reference's `MacroScopesView.review`.
        pub fn review(&self) -> Name {
            if self.scopes.is_empty() {
                return self.name.clone();
            }
            let separator = Name::str(self.name.clone(), MACRO_SCOPES_SEPARATOR);
            let imported = separator.append_core(&self.imported);
            let context = imported.append_core(&self.context);
            let mut reviewed = Name::str(context, MACRO_SCOPES_MARKER);
            for scope in &self.scopes {
                reviewed = Name::num(reviewed, *scope);
            }
            reviewed
        }
    }

    /// A malformed hygienic-name decoration.
    #[derive(Debug, Clone, PartialEq, Eq)]
    pub enum HygieneError {
        /// A `_hyg` decoration without any following scope.
        EmptyScopeStack { name: Name },
        /// The `_@` separator required by the hygienic-name grammar was absent.
        MissingSeparator { name: Name },
        /// The substrate cannot retain the original unbounded numeric component.
        OverflowingScope { name: Name },
    }

    /// Total, stack-safe `Name.extractMacroScopes`.
    pub fn extract_macro_scopes(name: &Name) -> Result<MacroScopesView, HygieneError> {
        if !name.has_macro_scopes() {
            return Ok(MacroScopesView {
                name: name.clone(),
                imported: Name::anonymous(),
                context: Name::anonymous(),
                scopes: Vec::new(),
            });
        }

        let components = name_components(name);
        let mut marker_end = components.len();
        while marker_end > 0 && matches!(components[marker_end - 1], NameComponent::Num { .. }) {
            marker_end -= 1;
        }
        let marker_index = marker_end
            .checked_sub(1)
            .ok_or_else(|| HygieneError::MissingSeparator { name: name.clone() })?;
        if !matches!(&components[marker_index], NameComponent::Str(value) if value == MACRO_SCOPES_MARKER)
        {
            return Err(HygieneError::MissingSeparator { name: name.clone() });
        }

        let mut scopes = Vec::with_capacity(components.len() - marker_end);
        for component in &components[marker_end..] {
            let NameComponent::Num { value, overflowed } = component else {
                return Err(HygieneError::MissingSeparator { name: name.clone() });
            };
            if *overflowed {
                return Err(HygieneError::OverflowingScope { name: name.clone() });
            }
            scopes.push(*value);
        }
        if scopes.is_empty() {
            return Err(HygieneError::EmptyScopeStack { name: name.clone() });
        }

        // `extractMainModule` walks backward from `_hyg`. The first numeric
        // component separates the current context from accumulated imported
        // context/scope components; without one, the first `_@` does.
        let mut cursor = marker_index;
        let mut imported_end = None;
        let separator_index = 'find_separator: loop {
            if cursor == 0 {
                return Err(HygieneError::MissingSeparator { name: name.clone() });
            }
            let index = cursor - 1;
            match &components[index] {
                NameComponent::Str(value) if value == MACRO_SCOPES_SEPARATOR => break index,
                NameComponent::Num { .. } => {
                    imported_end = Some(index + 1);
                    let mut imported_cursor = index;
                    loop {
                        if imported_cursor == 0 {
                            return Err(HygieneError::MissingSeparator { name: name.clone() });
                        }
                        let imported_index = imported_cursor - 1;
                        if matches!(&components[imported_index], NameComponent::Str(value) if value == MACRO_SCOPES_SEPARATOR)
                        {
                            break 'find_separator imported_index;
                        }
                        imported_cursor -= 1;
                    }
                }
                NameComponent::Str(_) => cursor -= 1,
            }
        };

        let context_start = imported_end.unwrap_or(separator_index + 1);
        Ok(MacroScopesView {
            name: name_from_components(&components[..separator_index]),
            imported: imported_end.map_or_else(Name::anonymous, |end| {
                name_from_components(&components[separator_index + 1..end])
            }),
            context: name_from_components(&components[context_start..marker_index]),
            scopes,
        })
    }

    /// Total, stack-safe `Name.addMacroScope`.
    pub fn add_macro_scope(
        context: &Name,
        name: &Name,
        scope: MacroScope,
    ) -> Result<Name, HygieneError> {
        if !name.has_macro_scopes() {
            let separator = Name::str(name.clone(), MACRO_SCOPES_SEPARATOR);
            let context = separator.append_core(context);
            return Ok(Name::num(Name::str(context, MACRO_SCOPES_MARKER), scope));
        }
        let mut view = extract_macro_scopes(name)?;
        if view.context == *context {
            return Ok(Name::num(name.clone(), scope));
        }
        let mut imported = view.imported.append_core(&view.context);
        for prior_scope in &view.scopes {
            imported = Name::num(imported, *prior_scope);
        }
        view.imported = imported;
        view.context = context.clone();
        view.scopes.clear();
        view.scopes.push(scope);
        Ok(view.review())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fmt::Write as _;
    use std::hash::{DefaultHasher, Hasher as _};

    #[derive(Debug, Clone, PartialEq, Eq, Hash)]
    struct LegacyName(LegacyRepr);

    #[derive(Debug, Clone, PartialEq, Eq, Hash)]
    enum LegacyRepr {
        Anonymous,
        Str(Box<LegacyStrNode>),
        Num(Box<LegacyNumNode>),
    }

    #[derive(Debug, Clone, PartialEq, Eq, Hash)]
    struct LegacyStrNode {
        pre: LegacyName,
        component: String,
        hash: u64,
    }

    #[derive(Debug, Clone, PartialEq, Eq, Hash)]
    struct LegacyNumNode {
        pre: LegacyName,
        component: u64,
        overflowed: bool,
        hash: u64,
    }

    impl LegacyName {
        fn anonymous() -> Self {
            Self(LegacyRepr::Anonymous)
        }

        fn str(pre: Self, component: &str) -> Self {
            let hash = mix_hash(pre.pin_hash(), string_hash(component));
            Self(LegacyRepr::Str(Box::new(LegacyStrNode {
                pre,
                component: component.to_owned(),
                hash,
            })))
        }

        fn num(pre: Self, component: u64) -> Self {
            let hash = mix_hash(pre.pin_hash(), component);
            Self(LegacyRepr::Num(Box::new(LegacyNumNode {
                pre,
                component,
                overflowed: false,
                hash,
            })))
        }

        fn num_overflowing(pre: Self, component: u64) -> Self {
            let hash = mix_hash(pre.pin_hash(), NUM_OVERFLOW_HASH);
            Self(LegacyRepr::Num(Box::new(LegacyNumNode {
                pre,
                component,
                overflowed: true,
                hash,
            })))
        }

        fn pin_hash(&self) -> u64 {
            match &self.0 {
                LegacyRepr::Anonymous => ANONYMOUS_HASH,
                LegacyRepr::Str(node) => node.hash,
                LegacyRepr::Num(node) => node.hash,
            }
        }
    }

    fn standard_hash(value: &impl std::hash::Hash) -> u64 {
        let mut hasher = DefaultHasher::new();
        value.hash(&mut hasher);
        hasher.finish()
    }

    fn normalized_legacy_debug(value: &LegacyName, pretty: bool) -> String {
        let rendered = if pretty {
            format!("{value:#?}")
        } else {
            format!("{value:?}")
        };
        rendered
            .replace("LegacyName", "Name")
            .replace("LegacyStrNode", "StrNode")
            .replace("LegacyNumNode", "NumNode")
    }

    fn recursive_cmp(left: &Name, right: &Name) -> std::cmp::Ordering {
        use std::cmp::Ordering;
        match (left.0.as_deref(), right.0.as_deref()) {
            (None, None) => Ordering::Equal,
            (None, Some(_)) => Ordering::Less,
            (Some(_), None) => Ordering::Greater,
            (Some(a), Some(b)) => match (&a.kind, &b.kind) {
                (
                    NameKind::Num {
                        component: ca,
                        overflowed: oa,
                    },
                    NameKind::Num {
                        component: cb,
                        overflowed: ob,
                    },
                ) => recursive_cmp(&a.pre, &b.pre).then_with(|| (ca, oa).cmp(&(cb, ob))),
                (NameKind::Num { .. }, NameKind::Str(_)) => Ordering::Less,
                (NameKind::Str(_), NameKind::Num { .. }) => Ordering::Greater,
                (NameKind::Str(sa), NameKind::Str(sb)) => {
                    recursive_cmp(&a.pre, &b.pre).then_with(|| sa.cmp(sb))
                }
            },
        }
    }

    fn recursive_quick_cmp_aux(left: &Name, right: &Name) -> std::cmp::Ordering {
        use std::cmp::Ordering;
        match (left.0.as_deref(), right.0.as_deref()) {
            (None, None) => Ordering::Equal,
            (None, Some(_)) => Ordering::Less,
            (Some(_), None) => Ordering::Greater,
            (Some(a), Some(b)) => match (&a.kind, &b.kind) {
                (
                    NameKind::Num {
                        component: ca,
                        overflowed: oa,
                    },
                    NameKind::Num {
                        component: cb,
                        overflowed: ob,
                    },
                ) => (ca, oa)
                    .cmp(&(cb, ob))
                    .then_with(|| recursive_quick_cmp_aux(&a.pre, &b.pre)),
                (NameKind::Num { .. }, NameKind::Str(_)) => Ordering::Less,
                (NameKind::Str(_), NameKind::Num { .. }) => Ordering::Greater,
                (NameKind::Str(sa), NameKind::Str(sb)) => sa
                    .cmp(sb)
                    .then_with(|| recursive_quick_cmp_aux(&a.pre, &b.pre)),
            },
        }
    }

    #[test]
    fn name_handle_is_pointer_sized() {
        assert_eq!(std::mem::size_of::<Name>(), std::mem::size_of::<usize>());
    }

    fn mixed_name(depth: usize) -> Name {
        let mut name = Name::anonymous();
        for index in 0..depth {
            name = match index % 3 {
                0 => Name::str(name, "segment"),
                1 => Name::num(name, index as u64),
                _ => Name::num_overflowing(name, index as u64),
            };
        }
        name
    }

    #[derive(Default)]
    struct CountingWriter {
        bytes: usize,
    }

    impl std::fmt::Write for CountingWriter {
        fn write_str(&mut self, text: &str) -> std::fmt::Result {
            self.bytes = self.bytes.checked_add(text.len()).ok_or(std::fmt::Error)?;
            Ok(())
        }
    }

    #[test]
    fn anonymous_hash_is_the_pin_constant() {
        assert_eq!(Name::anonymous().hash(), 1723);
    }

    #[test]
    fn str_hash_is_mix_of_parent_and_component() {
        let lean = Name::str(Name::anonymous(), "Lean");
        assert_eq!(lean.hash(), mix_hash(1723, string_hash("Lean")));
        let meta = Name::str(lean.clone(), "Meta");
        assert_eq!(meta.hash(), mix_hash(lean.hash(), string_hash("Meta")));
    }

    #[test]
    fn num_hash_mixes_value_and_overflow_uses_17() {
        let uniq = Name::str(Name::anonymous(), "_uniq");
        let n = Name::num(uniq.clone(), 231);
        assert_eq!(n.hash(), mix_hash(uniq.hash(), 231));
        assert!(!n.component_overflowed());

        let big = Name::num_overflowing(uniq.clone(), u64::MAX);
        assert_eq!(big.hash(), mix_hash(uniq.hash(), 17));
        assert!(big.component_overflowed());
    }

    #[test]
    fn structural_equality_and_display() {
        let a = Name::from_components(["Lean", "Meta", "run"]);
        let b = Name::str(
            Name::str(Name::str(Name::anonymous(), "Lean"), "Meta"),
            "run",
        );
        assert_eq!(a, b);
        assert_eq!(a.hash(), b.hash());
        assert_eq!(a.to_display_string(), "Lean.Meta.run");
        assert_eq!(Name::anonymous().to_display_string(), "[anonymous]");
        assert_eq!(a.parent().to_display_string(), "Lean.Meta");
        assert!(Name::anonymous().parent().is_anonymous());
    }

    #[test]
    fn shallow_traits_match_the_previous_derived_and_recursive_behavior() {
        let pairs = [
            (Name::anonymous(), LegacyName::anonymous()),
            (
                Name::str(Name::anonymous(), "Lean"),
                LegacyName::str(LegacyName::anonymous(), "Lean"),
            ),
            (
                Name::str(Name::str(Name::anonymous(), "Lean"), "Meta"),
                LegacyName::str(LegacyName::str(LegacyName::anonymous(), "Lean"), "Meta"),
            ),
            (
                Name::num(Name::str(Name::anonymous(), "_uniq"), 231),
                LegacyName::num(LegacyName::str(LegacyName::anonymous(), "_uniq"), 231),
            ),
            (
                Name::num_overflowing(Name::str(Name::anonymous(), "_uniq"), u64::MAX),
                LegacyName::num_overflowing(
                    LegacyName::str(LegacyName::anonymous(), "_uniq"),
                    u64::MAX,
                ),
            ),
            (
                Name::str(Name::num(Name::anonymous(), 7), "tail\nquoted"),
                LegacyName::str(LegacyName::num(LegacyName::anonymous(), 7), "tail\nquoted"),
            ),
        ];

        for (actual, legacy) in &pairs {
            assert_eq!(
                format!("{actual:?}"),
                normalized_legacy_debug(legacy, false)
            );
            assert_eq!(
                format!("{actual:#?}"),
                normalized_legacy_debug(legacy, true)
            );
            assert_eq!(standard_hash(actual), standard_hash(legacy));
        }

        for (left_index, (left, legacy_left)) in pairs.iter().enumerate() {
            for (right_index, (right, legacy_right)) in pairs.iter().enumerate() {
                assert_eq!(left == right, legacy_left == legacy_right);
                assert_eq!(left.cmp(right), recursive_cmp(left, right));
                assert_eq!(
                    left.quick_cmp_aux(right),
                    recursive_quick_cmp_aux(left, right),
                    "quickCmpAux mismatch at ({left_index}, {right_index})"
                );
            }
        }
    }

    #[test]
    fn structural_cmp_matches_recursion_across_colliding_prefixes_and_long_components() {
        let shared = mixed_name(20);
        let exact = Name::num(shared.clone(), 17);
        let overflow = Name::num_overflowing(shared.clone(), 17);
        assert_eq!(exact.hash(), overflow.hash());
        let prefixes = [
            Name::anonymous(),
            exact,
            overflow,
            Name::num(mixed_name(20), 17),
            Name::num_overflowing(mixed_name(20), 16),
            Name::num(shared.clone(), 18),
            Name::str(shared, "17"),
        ];

        // Exercise both sides of the eager byte limit. The final component
        // sometimes disagrees with the middle one or the colliding prefix.
        for len in [1, 64, 65, 1024] {
            let pad = "x".repeat(len - 1);
            let mut names = Vec::new();
            for prefix in &prefixes {
                for last in ["a", "z"] {
                    let middle = Name::str(prefix.clone(), format!("{pad}{last}"));
                    names.push(Name::str(middle.clone(), "α"));
                    names.push(Name::str(middle.clone(), "β"));
                    names.push(Name::num(middle, 0));
                }
            }
            for left in &names {
                for right in &names {
                    assert_eq!(left.cmp(right), recursive_cmp(left, right));
                }
            }
        }
    }

    /// The hygiene hooks Vellum needs (bead franken_lean-p8a), against the grammar
    /// `<name>._@.(<module>.<scopes>)*.<mainModule>._hyg.<scopes>`.
    ///
    /// A hygienic name is built here the way the elaborator builds one, rather than
    /// asserting on a literal, so the test states the shape it depends on.
    #[test]
    fn macro_scope_hooks_follow_the_pin_grammar() {
        let plain = Name::from_components(["Foo", "bar"]);
        assert!(
            !plain.has_macro_scopes(),
            "an ordinary name is not hygienic"
        );
        assert_eq!(
            plain.erase_macro_scopes(),
            plain,
            "erase is identity off-scope"
        );
        assert_eq!(
            plain.simp_macro_scopes(),
            plain,
            "simp is identity off-scope"
        );

        // Foo.bar._@.Mod._hyg.7
        let hygienic = Name::num(
            Name::str(Name::str(Name::str(plain.clone(), "_@"), "Mod"), "_hyg"),
            7,
        );
        assert!(
            hygienic.has_macro_scopes(),
            "the _hyg marker is found past the numeric tail"
        );
        assert_eq!(
            hygienic.erase_macro_scopes(),
            plain,
            "erase returns what preceded the _@ separator"
        );
        // simp keeps the numeric tail on top of the erased prefix: Foo.bar.7
        assert_eq!(hygienic.simp_macro_scopes(), Name::num(plain.clone(), 7));

        // Several scopes: the whole numeric tail survives simp, in order.
        let two_scopes = Name::num(hygienic.clone(), 9);
        assert!(two_scopes.has_macro_scopes());
        assert_eq!(two_scopes.erase_macro_scopes(), plain);
        assert_eq!(
            two_scopes.simp_macro_scopes(),
            Name::num(Name::num(plain.clone(), 7), 9)
        );

        // A `_hyg` marker with no `_@` separator erases to anonymous, exactly as
        // eraseMacroScopesAux does when it runs off the root.
        let no_separator = Name::num(Name::str(Name::anonymous(), "_hyg"), 1);
        assert!(no_separator.has_macro_scopes());
        assert_eq!(no_separator.erase_macro_scopes(), Name::anonymous());
    }

    /// `Name.appendCore` grafts the right-hand components onto the left, in order.
    #[test]
    fn append_core_grafts_components_root_first() {
        let a = Name::from_components(["Foo", "bar"]);
        let b = Name::from_components(["baz", "qux"]);
        assert_eq!(
            a.append_core(&b),
            Name::from_components(["Foo", "bar", "baz", "qux"])
        );
        assert_eq!(
            a.append_core(&Name::anonymous()),
            a,
            "anonymous is the unit"
        );
        assert_eq!(Name::anonymous().append_core(&b), b, "on the left too");

        // Numeric components keep their kind, and an overflowed component keeps the
        // saturation flag that changes its observable hash.
        let numeric = Name::num(Name::str(Name::anonymous(), "s"), 3);
        assert_eq!(
            a.append_core(&numeric),
            Name::num(Name::str(a.clone(), "s"), 3)
        );
        let overflowed = Name::num_overflowing(Name::anonymous(), 5);
        let appended = a.append_core(&overflowed);
        assert!(
            appended.component_overflowed(),
            "overflow flag survives the graft"
        );
        assert_eq!(appended.hash(), Name::num_overflowing(a, 5).hash());
    }

    /// Deep chains go through the same iterative walks as the rest of this type
    /// (bead franken_lean-p8a.1): the hooks must not reintroduce recursion.
    #[test]
    fn macro_scope_hooks_are_stack_bounded_on_deep_names() {
        let outcome = std::thread::Builder::new()
            .stack_size(1024 * 1024)
            .spawn(|| {
                const DEPTH: usize = 100_000;
                let deep = mixed_name(DEPTH);
                assert!(!deep.has_macro_scopes());
                assert_eq!(deep.erase_macro_scopes(), deep);

                let hygienic = Name::num(Name::str(Name::str(deep.clone(), "_@"), "_hyg"), 1);
                assert!(hygienic.has_macro_scopes());
                assert_eq!(hygienic.erase_macro_scopes(), deep);
                assert_eq!(hygienic.simp_macro_scopes(), Name::num(deep.clone(), 1));

                let grafted = deep.append_core(&Name::from_components(["tail"]));
                assert_eq!(
                    grafted.to_display_string().len(),
                    deep.to_display_string().len() + 5
                );
            })
            .expect("spawn bounded-stack hygiene worker")
            .join();
        assert!(
            outcome.is_ok(),
            "a macro-scope hook exhausted the bounded worker stack"
        );
    }

    /// `Name.quickLt` had no caller and no test anywhere in the workspace — found
    /// while auditing what ci/PARITY_LEDGER.txt could honestly claim. It is the
    /// `NameSet`/`NameMap` ordering predicate, so it must agree with `quickCmp`
    /// exactly, on every pair, in both directions.
    #[test]
    fn quick_lt_agrees_with_quick_cmp_on_every_pair() {
        let names = [
            Name::anonymous(),
            Name::str(Name::anonymous(), "a"),
            Name::str(Name::anonymous(), "b"),
            Name::num(Name::anonymous(), 0),
            Name::num(Name::anonymous(), 1),
            Name::str(Name::str(Name::anonymous(), "a"), "b"),
            Name::num(Name::str(Name::anonymous(), "a"), 7),
            mixed_name(8),
        ];
        for (left_index, left) in names.iter().enumerate() {
            for (right_index, right) in names.iter().enumerate() {
                assert_eq!(
                    left.quick_lt(right),
                    left.quick_cmp(right) == std::cmp::Ordering::Less,
                    "quickLt disagrees with quickCmp at ({left_index}, {right_index})"
                );
                assert!(
                    !(left.quick_lt(right) && right.quick_lt(left)),
                    "quickLt is antisymmetric at ({left_index}, {right_index})"
                );
            }
            assert!(
                !left.quick_lt(left),
                "quickLt is irreflexive at {left_index}"
            );
        }
    }

    #[test]
    fn deep_name_operations_and_randomized_clone_drops_are_stack_bounded() {
        let outcome = std::thread::Builder::new()
            .stack_size(1024 * 1024)
            .spawn(|| {
                const DEPTH: usize = 100_000;
                let left = mixed_name(DEPTH);
                let right = mixed_name(DEPTH);

                assert!(left == right, "independently built deep names differ");
                assert_eq!(standard_hash(&left), standard_hash(&right));
                assert_eq!(left.cmp(&right), std::cmp::Ordering::Equal);
                let long = "x".repeat(1024);
                assert_eq!(
                    Name::str(left.clone(), long.clone()).cmp(&Name::str(right.clone(), long)),
                    std::cmp::Ordering::Equal
                );
                assert_eq!(left.quick_cmp(&right), std::cmp::Ordering::Equal);
                assert_eq!(left.quick_cmp_aux(&right), std::cmp::Ordering::Equal);

                let mut debug_sink = CountingWriter::default();
                write!(&mut debug_sink, "{left:?}").expect("counting writer is infallible");
                assert!(debug_sink.bytes > DEPTH);

                let shared = left.clone();
                let earlier = Name::str(shared.clone(), "a");
                let later = Name::str(shared, "b");
                assert!(earlier != later);
                assert_eq!(earlier.cmp(&later), std::cmp::Ordering::Less);
                assert_eq!(earlier.quick_cmp_aux(&later), std::cmp::Ordering::Less);

                let mut cursor = right.clone();
                let mut clones = Vec::with_capacity(128);
                for _ in 0..128 {
                    clones.push(cursor.clone());
                    for _ in 0..257 {
                        cursor = cursor.parent();
                    }
                }
                let mut state = 0x4d59_5df4_d0f3_3173_u64;
                for index in (1..clones.len()).rev() {
                    state = state
                        .wrapping_mul(6364136223846793005)
                        .wrapping_add(1442695040888963407);
                    clones.swap(index, state as usize % (index + 1));
                }
                while let Some(name) = clones.pop() {
                    drop(name);
                }
            })
            .expect("spawn bounded-stack Name worker")
            .join();
        assert!(
            outcome.is_ok(),
            "deep Name operations exhausted the bounded worker stack"
        );
    }

    #[test]
    fn concurrent_final_owner_drop_is_stack_bounded_and_recovers() {
        let root = mixed_name(100_000);
        let clone = root.clone();
        let barrier = Arc::new(std::sync::Barrier::new(3));
        let spawn = |name, barrier: Arc<std::sync::Barrier>| {
            std::thread::Builder::new()
                .stack_size(1024 * 1024)
                .spawn(move || {
                    barrier.wait();
                    drop(name);
                })
                .expect("spawn concurrent Name dropper")
        };
        let first = spawn(root, barrier.clone());
        let second = spawn(clone, barrier.clone());
        barrier.wait();
        first.join().expect("first Name dropper completes");
        second.join().expect("second Name dropper completes");

        let recovery = Name::str(Name::anonymous(), "recovery");
        assert_eq!(recovery.to_display_string(), "recovery");
        assert_eq!(recovery, recovery.clone());
    }
}
