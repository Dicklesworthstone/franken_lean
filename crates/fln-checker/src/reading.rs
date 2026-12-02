//! The identity of one reading of a declaration, independent of how its terms
//! share subterms (bead `franken_lean-z8j.1.14`).
//!
//! The council compares two readings of every `.olean` declaration: the one K1
//! judges (decoded by `fln-olean`) and the checker's own ([`crate::olean`]). Two
//! decoders legitimately share subterms differently, so arena positions cannot be
//! compared. Each node is hashed from its own fields and its children's digests
//! instead, once per node, so the cost is linear in the shared size of the term,
//! never in its tree size.
use crate::environment::{
    ConstantKind, ConstantSafety, ConstructorDeclaration, DefinitionSafety, InductiveDeclaration,
    QuotientKind, ReducibilityHint,
};
use crate::wire::{BinderStyle, ExprNode, LevelNode, MetadataValue, NamePart, WireExpr, WireName};
use fln_hash::domain::{Digest, Domain, DomainHasher};

fn hasher(kind: &[u8]) -> DomainHasher {
    let mut hasher = DomainHasher::new(Domain::CacheKey);
    hasher.update(b"fln.checker-reading/1\0");
    field(&mut hasher, kind);
    hasher
}

#[inline]
fn expr_hasher() -> DomainHasher {
    static BASE: std::sync::OnceLock<DomainHasher> = std::sync::OnceLock::new();
    BASE.get_or_init(|| hasher(b"expr")).clone()
}

#[inline]
fn level_hasher() -> DomainHasher {
    static BASE: std::sync::OnceLock<DomainHasher> = std::sync::OnceLock::new();
    BASE.get_or_init(|| hasher(b"level")).clone()
}

fn field(hasher: &mut DomainHasher, bytes: &[u8]) {
    hasher.update(&(bytes.len() as u64).to_le_bytes());
    hasher.update(bytes);
}

pub(crate) fn name(hasher: &mut DomainHasher, name: &WireName) {
    hasher.update(&(name.parts().len() as u64).to_le_bytes());
    for part in name.parts() {
        match part {
            NamePart::Text(text) => {
                hasher.update(&[0]);
                field(hasher, text.as_bytes());
            }
            NamePart::Numeric { value, overflowed } => {
                hasher.update(&[1, u8::from(*overflowed)]);
                hasher.update(&value.to_le_bytes());
            }
        }
    }
}

pub(crate) fn names(hasher: &mut DomainHasher, list: &[WireName]) {
    hasher.update(&(list.len() as u64).to_le_bytes());
    for item in list {
        name(hasher, item);
    }
}

fn level_digests(levels: &[LevelNode]) -> Vec<Digest> {
    let mut digests = Vec::with_capacity(levels.len());
    for node in levels {
        digests.push(level_node_digest(node, &digests));
    }
    digests
}

/// Hash a validated level node whose children precede it in the digest table.
pub(crate) fn level_node_digest(node: &LevelNode, digests: &[Digest]) -> Digest {
    let child = |id: crate::wire::LevelId| digests[id.index()].0;
    let mut h = level_hasher();
    match node {
        LevelNode::Zero => h.update(&[0]),
        LevelNode::Succ(of) => h.update(&[1]).update(&child(*of)),
        LevelNode::Max(left, right) => h.update(&[2]).update(&child(*left)).update(&child(*right)),
        LevelNode::IMax(left, right) => h.update(&[3]).update(&child(*left)).update(&child(*right)),
        LevelNode::Parameter(n) => {
            h.update(&[4]);
            name(&mut h, n);
            &mut h
        }
        LevelNode::Meta(n) => {
            h.update(&[5]);
            name(&mut h, n);
            &mut h
        }
    };
    h.finalize()
}

fn style(style: BinderStyle) -> u8 {
    match style {
        BinderStyle::Default => 0,
        BinderStyle::Implicit => 1,
        BinderStyle::StrictImplicit => 2,
        BinderStyle::InstanceImplicit => 3,
    }
}

/// The digest of a term, from its root, modulo sharing. Arenas place children
/// before parents, so one forward pass sees every child before its parent.
pub fn expr_digest(expr: &WireExpr) -> Digest {
    let levels = level_digests(expr.levels());
    let mut digests = Vec::with_capacity(expr.nodes().len());
    for node in expr.nodes() {
        digests.push(expr_node_digest(node, &levels, &digests));
    }
    digests
        .get(expr.root().index())
        .copied()
        .unwrap_or(Digest([0; 32]))
}

/// Hash a validated expression node with previously read child expressions and levels.
pub(crate) fn expr_node_digest(node: &ExprNode, levels: &[Digest], digests: &[Digest]) -> Digest {
    let child = |id: crate::wire::ExprId| digests[id.index()].0;
    let mut h = expr_hasher();
    match node {
        ExprNode::Bound { index } => {
            h.update(&[0]).update(&index.to_le_bytes());
        }
        ExprNode::Free { name: n } => {
            h.update(&[1]);
            name(&mut h, n);
        }
        ExprNode::Meta { name: n } => {
            h.update(&[2]);
            name(&mut h, n);
        }
        ExprNode::Sort { level } => {
            h.update(&[3]).update(&levels[level.index()].0);
        }
        ExprNode::Constant {
            name: n,
            levels: us,
        } => {
            h.update(&[4]);
            name(&mut h, n);
            h.update(&(us.len() as u64).to_le_bytes());
            for u in us {
                h.update(&levels[u.index()].0);
            }
        }
        ExprNode::Apply { function, argument } => {
            h.update(&[5])
                .update(&child(*function))
                .update(&child(*argument));
        }
        ExprNode::Lambda {
            binder_name,
            binder_type,
            body,
            style: s,
        }
        | ExprNode::Forall {
            binder_name,
            binder_type,
            body,
            style: s,
        } => {
            h.update(&[if matches!(node, ExprNode::Lambda { .. }) {
                6
            } else {
                7
            }]);
            name(&mut h, binder_name);
            h.update(&child(*binder_type))
                .update(&child(*body))
                .update(&[style(*s)]);
        }
        ExprNode::Let {
            declaration_name,
            type_,
            value,
            body,
            non_dependent,
        } => {
            h.update(&[8]);
            name(&mut h, declaration_name);
            h.update(&child(*type_))
                .update(&child(*value))
                .update(&child(*body))
                .update(&[u8::from(*non_dependent)]);
        }
        ExprNode::NatLiteral { limbs_le } => {
            h.update(&[9])
                .update(&(limbs_le.len() as u64).to_le_bytes());
            for limb in limbs_le {
                h.update(&limb.to_le_bytes());
            }
        }
        ExprNode::StringLiteral(text) => {
            h.update(&[10]);
            field(&mut h, text.as_bytes());
        }
        ExprNode::Metadata {
            entries,
            expression,
        } => {
            h.update(&[11])
                .update(&(entries.len() as u64).to_le_bytes());
            for (key, value) in entries {
                name(&mut h, key);
                match value {
                    MetadataValue::Text(text) => {
                        h.update(&[0]);
                        field(&mut h, text.as_bytes());
                    }
                    MetadataValue::Bool(value) => {
                        h.update(&[1, u8::from(*value)]);
                    }
                    MetadataValue::Name(value) => {
                        h.update(&[2]);
                        name(&mut h, value);
                    }
                    MetadataValue::Nat(value) => {
                        h.update(&[3]).update(&value.to_le_bytes());
                    }
                    MetadataValue::Int(value) => {
                        h.update(&[4]).update(&value.to_le_bytes());
                    }
                    MetadataValue::Syntax(value) => {
                        h.update(&[5]).update(&value.to_le_bytes());
                    }
                }
            }
            h.update(&child(*expression));
        }
        ExprNode::Projection {
            structure_name,
            index,
            expression,
        } => {
            h.update(&[12]);
            name(&mut h, structure_name);
            h.update(&index.to_le_bytes()).update(&child(*expression));
        }
    }
    h.finalize()
}

/// Shared declaration digest encoding. The readers supply their own fields and
/// term root digests. The encoding is independent of the term arena layout.
pub(crate) struct ConstantDigest(DomainHasher);

pub(crate) enum BodyDigest<'a> {
    None,
    Definition(Digest, ReducibilityHint, DefinitionSafety, &'a [WireName]),
    Theorem(Digest, &'a [WireName]),
    Opaque(Digest, &'a [WireName]),
}

pub(crate) struct RecursorDigest<'a> {
    pub parameters: u32,
    pub indices: u32,
    pub motives: u32,
    pub minors: u32,
    pub k: bool,
    pub mutual: &'a [WireName],
}

impl ConstantDigest {
    pub(crate) fn new(
        declaration: &WireName,
        level_parameters: &[WireName],
        type_: Digest,
        kind: ConstantKind,
        safety: ConstantSafety,
        body: BodyDigest<'_>,
    ) -> Self {
        let mut h = hasher(b"constant");
        name(&mut h, declaration);
        names(&mut h, level_parameters);
        h.update(&type_.0);
        h.update(&[
            match kind {
                ConstantKind::Axiom => 0,
                ConstantKind::Theorem => 1,
                ConstantKind::Opaque => 2,
                ConstantKind::Definition => 3,
                ConstantKind::Inductive => 4,
                ConstantKind::Constructor => 5,
                ConstantKind::Recursor => 6,
                ConstantKind::Quotient => 7,
            },
            match safety {
                ConstantSafety::Safe => 0,
                ConstantSafety::Unsafe => 1,
            },
        ]);
        match body {
            BodyDigest::None => {
                h.update(&[0]);
            }
            BodyDigest::Definition(value, hint, safety, mutual) => {
                h.update(&[1]).update(&value.0);
                match hint {
                    ReducibilityHint::Opaque => h.update(&[0]),
                    ReducibilityHint::Abbrev => h.update(&[1]),
                    ReducibilityHint::Regular(height) => {
                        h.update(&[2]).update(&height.to_le_bytes())
                    }
                };
                h.update(&[match safety {
                    DefinitionSafety::Unsafe => 0,
                    DefinitionSafety::Safe => 1,
                    DefinitionSafety::Partial => 2,
                }]);
                names(&mut h, mutual);
            }
            BodyDigest::Theorem(value, mutual) => {
                h.update(&[2]).update(&value.0);
                names(&mut h, mutual);
            }
            BodyDigest::Opaque(value, mutual) => {
                h.update(&[3]).update(&value.0);
                names(&mut h, mutual);
            }
        }
        Self(h)
    }

    pub(crate) fn plain(mut self) -> Digest {
        self.0.update(&[0]);
        self.0.finalize()
    }

    pub(crate) fn inductive(mut self, fields: &InductiveDeclaration) -> Digest {
        self.0
            .update(&[1])
            .update(&fields.num_parameters().to_le_bytes())
            .update(&fields.num_indices().to_le_bytes())
            .update(&fields.num_nested().to_le_bytes())
            .update(&[
                u8::from(fields.is_recursive()),
                u8::from(fields.is_reflexive()),
            ]);
        names(&mut self.0, fields.mutual());
        names(&mut self.0, fields.constructors());
        self.0.finalize()
    }

    pub(crate) fn constructor(mut self, fields: &ConstructorDeclaration) -> Digest {
        self.0.update(&[2]);
        name(&mut self.0, fields.inductive());
        self.0
            .update(&fields.index().to_le_bytes())
            .update(&fields.num_parameters().to_le_bytes())
            .update(&fields.num_fields().to_le_bytes());
        self.0.finalize()
    }

    pub(crate) fn recursor<'a>(
        mut self,
        fields: RecursorDigest<'_>,
        rules: impl ExactSizeIterator<Item = (&'a WireName, u32, Digest)>,
    ) -> Digest {
        self.0
            .update(&[3])
            .update(&fields.parameters.to_le_bytes())
            .update(&fields.indices.to_le_bytes())
            .update(&fields.motives.to_le_bytes())
            .update(&fields.minors.to_le_bytes())
            .update(&[u8::from(fields.k)])
            .update(&(rules.len() as u64).to_le_bytes());
        names(&mut self.0, fields.mutual);
        for (constructor, fields, rhs) in rules {
            name(&mut self.0, constructor);
            self.0.update(&fields.to_le_bytes()).update(&rhs.0);
        }
        self.0.finalize()
    }

    pub(crate) fn quotient(mut self, kind: QuotientKind) -> Digest {
        self.0.update(&[
            4,
            match kind {
                QuotientKind::Type => 0,
                QuotientKind::Constructor => 1,
                QuotientKind::Lift => 2,
                QuotientKind::Induction => 3,
            },
        ]);
        self.0.finalize()
    }
}
