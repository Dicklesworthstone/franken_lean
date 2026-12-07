//! §15.3b — Multi-level semantic diff (`fln diff`) and conflict-aware semantic
//! merge (blocking silent Git merges when instance/simp/notation/read-after-write
//! effects collide).

use std::collections::{BTreeMap, BTreeSet};

use fln_core::name::Name;

use crate::DiffLevel;

/// Multi-level semantic fingerprint of one declaration for `fln diff` and
/// semantic merge (§15.3b).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DeclSemanticSnapshot {
    pub name: Name,
    /// Per-level content fingerprints across [`DiffLevel`].
    pub level_digests: BTreeMap<DiffLevel, [u8; 32]>,
    /// Upstream declarations this declaration reads.
    pub reads_decls: BTreeSet<Name>,
    /// Extension keys (instance heads, simp sets, coercions) this declaration reads.
    pub reads_extensions: BTreeSet<Name>,
    /// Extension keys (instance registrations, `@[simp]`, coercions) this declaration writes.
    pub writes_extensions: BTreeSet<Name>,
    /// Syntax/grammar components this declaration reads.
    pub reads_grammar: BTreeSet<Name>,
    /// Syntax/grammar components this declaration writes (notations/macros).
    pub writes_grammar: BTreeSet<Name>,
}

impl DeclSemanticSnapshot {
    pub fn new(name: Name) -> Self {
        Self {
            name,
            level_digests: BTreeMap::new(),
            reads_decls: BTreeSet::new(),
            reads_extensions: BTreeSet::new(),
            writes_extensions: BTreeSet::new(),
            reads_grammar: BTreeSet::new(),
            writes_grammar: BTreeSet::new(),
        }
    }

    pub fn with_level(mut self, level: DiffLevel, digest: [u8; 32]) -> Self {
        self.level_digests.insert(level, digest);
        self
    }
}

/// Diff summary for one modified declaration across all 8 [`DiffLevel`]s.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DeclDiffEntry {
    pub name: Name,
    pub changed_levels: BTreeSet<DiffLevel>,
    /// True iff ONLY proof/evidence/source levels changed (interface, syntax,
    /// reduction, extension, and executable fingerprints are unchanged).
    pub is_proof_only: bool,
}

/// Complete multi-level semantic diff report (§15.3b).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SemanticDiffReport {
    pub added: Vec<Name>,
    pub removed: Vec<Name>,
    pub modified: Vec<DeclDiffEntry>,
    /// True iff zero declarations were added/removed and every modified
    /// declaration is strictly proof-only (or zero modifications exist).
    pub all_changes_proof_only: bool,
}

/// Compute a deterministic multi-level semantic diff between `before` and `after`.
pub fn semantic_diff(
    before: &BTreeMap<Name, DeclSemanticSnapshot>,
    after: &BTreeMap<Name, DeclSemanticSnapshot>,
) -> SemanticDiffReport {
    let mut added = Vec::new();
    let mut removed = Vec::new();
    let mut modified = Vec::new();

    for name in after.keys() {
        if !before.contains_key(name) {
            added.push(name.clone());
        }
    }
    for (name, old) in before {
        let Some(new) = after.get(name) else {
            removed.push(name.clone());
            continue;
        };
        let mut changed = BTreeSet::new();
        for level in ALL_DIFF_LEVELS {
            if old.level_digests.get(&level) != new.level_digests.get(&level) {
                changed.insert(level);
            }
        }
        if old.writes_extensions != new.writes_extensions
            || old.reads_extensions != new.reads_extensions
        {
            changed.insert(DiffLevel::Extension);
        }
        if old.writes_grammar != new.writes_grammar || old.reads_grammar != new.reads_grammar {
            changed.insert(DiffLevel::Syntax);
        }
        if !changed.is_empty() {
            let is_proof_only = !changed.contains(&DiffLevel::Syntax)
                && !changed.contains(&DiffLevel::Interface)
                && !changed.contains(&DiffLevel::Reduction)
                && !changed.contains(&DiffLevel::Extension)
                && !changed.contains(&DiffLevel::Executable);
            modified.push(DeclDiffEntry {
                name: name.clone(),
                changed_levels: changed,
                is_proof_only,
            });
        }
    }

    let all_changes_proof_only =
        added.is_empty() && removed.is_empty() && modified.iter().all(|m| m.is_proof_only);

    SemanticDiffReport {
        added,
        removed,
        modified,
        all_changes_proof_only,
    }
}

const ALL_DIFF_LEVELS: [DiffLevel; 8] = [
    DiffLevel::Source,
    DiffLevel::Syntax,
    DiffLevel::Interface,
    DiffLevel::Proof,
    DiffLevel::Reduction,
    DiffLevel::Extension,
    DiffLevel::Executable,
    DiffLevel::Evidence,
];

/// Structured reason why two branches cannot silently auto-merge (§15.3b).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SemanticConflictKind {
    /// Both branches modified or added/removed the same declaration incompatibly.
    SameDeclarationDivergence { name: Name },
    /// One branch modified/removed a declaration that the other branch's
    /// modified/added declaration reads (read-after-write hazard).
    ReadAfterWriteHazard { writer: Name, reader: Name },
    /// Both branches write to the same extension key (instance/simp/coercion)
    /// or one branch writes an extension key that the other branch reads.
    ExtensionConflict {
        extension: Name,
        left_decl: Name,
        right_decl: Name,
    },
    /// Both branches write to the same grammar/notation key or one branch
    /// writes a grammar key that the other branch reads.
    GrammarConflict {
        grammar: Name,
        left_decl: Name,
        right_decl: Name,
    },
}

/// Outcome of conflict-aware semantic merge (§15.3b).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SemanticMergeOutcome {
    /// Branches commute cleanly; `merged` is order-independent (`left+right == right+left`)
    /// and still requires Crucible re-checking before admission.
    Merged {
        merged: BTreeMap<Name, DeclSemanticSnapshot>,
    },
    /// Silent merge blocked with exact semantic conflict diagnostics.
    Blocked {
        conflicts: Vec<SemanticConflictKind>,
    },
}

/// Three-way conflict-aware semantic merge (§15.3b): merges two branches
/// `left` and `right` relative to `base` iff their semantic transactions
/// commute with zero declaration divergence, read-after-write hazards,
/// extension write/read collisions, or grammar write/read collisions.
pub fn semantic_merge(
    base: &BTreeMap<Name, DeclSemanticSnapshot>,
    left: &BTreeMap<Name, DeclSemanticSnapshot>,
    right: &BTreeMap<Name, DeclSemanticSnapshot>,
) -> SemanticMergeOutcome {
    let mut conflicts = Vec::new();
    let mut left_changed: BTreeSet<Name> = BTreeSet::new();
    let mut right_changed: BTreeSet<Name> = BTreeSet::new();
    // Declarations where one branch differs from the other (convergent identical
    // edits `l == r != b` are already seen identically by both sides and must not
    // trigger false cross-branch hazards).
    let mut left_exclusive: BTreeSet<Name> = BTreeSet::new();
    let mut right_exclusive: BTreeSet<Name> = BTreeSet::new();

    let all_names: BTreeSet<Name> = base
        .keys()
        .chain(left.keys())
        .chain(right.keys())
        .cloned()
        .collect();

    for name in &all_names {
        let b = base.get(name);
        let l = left.get(name);
        let r = right.get(name);
        let l_diff = l != b;
        let r_diff = r != b;
        let sides_differ = l != r;
        if l_diff {
            left_changed.insert(name.clone());
            if sides_differ {
                left_exclusive.insert(name.clone());
            }
        }
        if r_diff {
            right_changed.insert(name.clone());
            if sides_differ {
                right_exclusive.insert(name.clone());
            }
        }
        if l_diff && r_diff && sides_differ {
            conflicts.push(SemanticConflictKind::SameDeclarationDivergence { name: name.clone() });
        }
    }

    // Check read-after-write hazards between branch-exclusive changes on opposite sides.
    for l_name in &left_exclusive {
        if let Some(l_snap) = left.get(l_name) {
            for r_name in &right_exclusive {
                if l_name == r_name {
                    continue;
                }
                if l_snap.reads_decls.contains(r_name) {
                    conflicts.push(SemanticConflictKind::ReadAfterWriteHazard {
                        writer: r_name.clone(),
                        reader: l_name.clone(),
                    });
                }
            }
        }
    }
    for r_name in &right_exclusive {
        if let Some(r_snap) = right.get(r_name) {
            for l_name in &left_exclusive {
                if l_name == r_name {
                    continue;
                }
                if r_snap.reads_decls.contains(l_name) {
                    conflicts.push(SemanticConflictKind::ReadAfterWriteHazard {
                        writer: l_name.clone(),
                        reader: r_name.clone(),
                    });
                }
            }
        }
    }

    // Check extension and grammar write-write and write-read collisions
    // (including DELETIONS of extension/grammar-writing declarations from `base`,
    // the exact silent-merge failure mode Git cannot see!).
    let ext_writes =
        |branch: &BTreeMap<Name, DeclSemanticSnapshot>, name: &Name| -> BTreeSet<Name> {
            let mut s = BTreeSet::new();
            if let Some(snap) = base.get(name) {
                s.extend(snap.writes_extensions.iter().cloned());
            }
            if let Some(snap) = branch.get(name) {
                s.extend(snap.writes_extensions.iter().cloned());
            }
            s
        };
    let gram_writes =
        |branch: &BTreeMap<Name, DeclSemanticSnapshot>, name: &Name| -> BTreeSet<Name> {
            let mut s = BTreeSet::new();
            if let Some(snap) = base.get(name) {
                s.extend(snap.writes_grammar.iter().cloned());
            }
            if let Some(snap) = branch.get(name) {
                s.extend(snap.writes_grammar.iter().cloned());
            }
            s
        };
    let ext_reads =
        |branch: &BTreeMap<Name, DeclSemanticSnapshot>, name: &Name| -> BTreeSet<Name> {
            branch
                .get(name)
                .map(|snap| snap.reads_extensions.clone())
                .unwrap_or_default()
        };
    let gram_reads =
        |branch: &BTreeMap<Name, DeclSemanticSnapshot>, name: &Name| -> BTreeSet<Name> {
            branch
                .get(name)
                .map(|snap| snap.reads_grammar.clone())
                .unwrap_or_default()
        };

    for l_name in &left_exclusive {
        let l_ext_w = ext_writes(left, l_name);
        let l_ext_r = ext_reads(left, l_name);
        let l_gram_w = gram_writes(left, l_name);
        let l_gram_r = gram_reads(left, l_name);
        for r_name in &right_exclusive {
            if l_name == r_name {
                continue;
            }
            let r_ext_w = ext_writes(right, r_name);
            let r_ext_r = ext_reads(right, r_name);
            let r_gram_w = gram_writes(right, r_name);
            let r_gram_r = gram_reads(right, r_name);

            for ext in l_ext_w
                .intersection(&r_ext_w)
                .chain(l_ext_w.intersection(&r_ext_r))
                .chain(l_ext_r.intersection(&r_ext_w))
            {
                let c = SemanticConflictKind::ExtensionConflict {
                    extension: ext.clone(),
                    left_decl: l_name.clone(),
                    right_decl: r_name.clone(),
                };
                if !conflicts.contains(&c) {
                    conflicts.push(c);
                }
            }
            for gram in l_gram_w
                .intersection(&r_gram_w)
                .chain(l_gram_w.intersection(&r_gram_r))
                .chain(l_gram_r.intersection(&r_gram_w))
            {
                let c = SemanticConflictKind::GrammarConflict {
                    grammar: gram.clone(),
                    left_decl: l_name.clone(),
                    right_decl: r_name.clone(),
                };
                if !conflicts.contains(&c) {
                    conflicts.push(c);
                }
            }
        }
    }

    if !conflicts.is_empty() {
        return SemanticMergeOutcome::Blocked { conflicts };
    }

    let mut merged = BTreeMap::new();
    for name in &all_names {
        let chosen = if left_changed.contains(name) {
            left.get(name)
        } else if right_changed.contains(name) {
            right.get(name)
        } else {
            base.get(name)
        };
        if let Some(snap) = chosen {
            merged.insert(name.clone(), snap.clone());
        }
    }

    SemanticMergeOutcome::Merged { merged }
}
