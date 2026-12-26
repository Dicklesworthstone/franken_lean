//! Bind hash and natural scalar operations to complete admitted Prelude models.
//!
//! The already-extracted computed-Name inventory includes the entire `mixHash`
//! dependency closure. Treat it only as a pool of pinned declaration digests:
//! walk this root's actual type, value, families and recursor rules, requiring
//! every reached declaration to match. Unrelated Name declarations are not
//! required. The source-built Prelude elaborates different recursive workers
//! and proof terms. Match that entire closure separately, never a mixture of
//! rows picked from either producer. No comparison data admit declarations.

use super::*;
use fln_hash::domain::{Domain, DomainHasher};
use std::collections::HashMap;

const MODEL_POOL: &str = include_str!("../runtime/implemented_by_names.txt");

// Reproduce from a native build of the vendored Init/Prelude.lean with
// cargo run -p fln --example extract_text_equality -- SourcePrelude <Prelude.olean>
// (stderr). A digest covers the name, type, body and safety of every declaration the
// operation reaches, theorems included; the count is how many there are.
type SourceModel = (usize, &'static str);
const SOURCE_MIX: SourceModel = (
    103,
    "40736b32e9c8a56be04be911818c5f34b6c579a1bb5e1f3e4e735db3420d1f81",
);

fn allocation(requested: usize) -> IngressError {
    IngressError::AllocationFailure {
        resource: IngressResource::Nodes,
        requested,
    }
}

fn push<T>(
    pending: &mut Vec<T>,
    value: T,
    visited: &mut usize,
    limits: IngressLimits,
) -> Result<(), IngressError> {
    charge_catalog_node(visited, limits)?;
    pending
        .try_reserve(1)
        .map_err(|_| allocation(pending.len().saturating_add(1)))?;
    pending.push(value);
    Ok(())
}

pub(crate) fn matches(
    environment: &Environment,
    requested: &Name,
    externs: &mut Option<fln_elab::externs::ExternTable>,
    visited: &mut usize,
    limits: IngressLimits,
) -> Result<bool, IngressError> {
    if requested != &Name::from_components(["mixHash"]) {
        return Ok(false);
    }
    if !extern_attribute_matches(environment, requested, true, externs, visited, limits)? {
        return Ok(false);
    }
    let mut expected = HashMap::new();
    for line in MODEL_POOL.lines() {
        charge_catalog_node(visited, limits)?;
        let mut columns = line.split('\t');
        let encoded = columns.next().expect("fixed hash dependency name");
        let digest = columns.next().expect("fixed hash dependency digest");
        let mut label = Name::anonymous();
        for component in encoded.split('/') {
            charge_catalog_node(visited, limits)?;
            label = if let Some(text) = component.strip_prefix("s:") {
                Name::str(label, text)
            } else if let Some(number) = component.strip_prefix("n:") {
                Name::num(label, number.parse().expect("fixed hash name component"))
            } else {
                unreachable!("fixed hash dependency encoding")
            };
        }
        expected
            .try_reserve(1)
            .map_err(|_| allocation(expected.len().saturating_add(1)))?;
        expected.insert(label, digest);
    }
    if !closure_matches(
        environment,
        requested,
        externs,
        visited,
        limits,
        Some(&expected),
        SOURCE_MIX,
    )? {
        return Err(IngressError::UnsupportedNode {
            kind: "hash mixer dependency differs from the exact pinned model",
        });
    }
    Ok(true)
}

/// The alternate model is only for a selected generated extern, never a
/// same-named pure definition. Do not mark pin-specific cache rows verified.
pub(super) fn source_scalar(
    environment: &Environment,
    requested: &Name,
    externs: &mut Option<fln_elab::externs::ExternTable>,
    visited: &mut usize,
    limits: IngressLimits,
) -> Result<bool, IngressError> {
    use fln_core::name::LeafView;
    let space = requested.parent();
    let model: SourceModel = if space == Name::from_components(["String"]) {
        match requested.leaf_view() {
            LeafView::Str("hash") => (
                274,
                "15236f5a273a8c43074ba7d081b04e32bd995a3da886c149267531d7b5679ad6",
            ),
            LeafView::Str("utf8ByteSize") => (
                267,
                "a0457441d4beffe1b4a7f5814eda0a15409066b4bf6e17f85ffcbff2b6d58439",
            ),
            LeafView::Str("ofList") => (
                262,
                "258469b022c4b2590718ebe7a397c47c1250abb6c0b5b64552a5939ce9047f61",
            ),
            _ => return Ok(false),
        }
    } else if space == Name::from_components(["Nat"]) {
        match requested.leaf_view() {
            LeafView::Str("beq") => (
                16,
                "c806655b50cd470de19c770191c91a96c0f5d7c987fe4021b5824d900eb01a68",
            ),
            LeafView::Str("ble") => (
                16,
                "1910647b0575cc0728154e5ed159251fcbd191c2d8226710af714ee010120c0c",
            ),
            LeafView::Str("mul") => (
                19,
                "cfe37d23ccc9e2179fc75dd195c554dea10996b521a456499b5aec04e6e24738",
            ),
            LeafView::Str("sub") => (
                18,
                "cbfd1fdd362f8bd5e527fdfc0d68a341028c2db8b8b03ff2ad9ce2c2a7171550",
            ),
            LeafView::Str("pow") => (
                21,
                "4c5b9ccfcda1f19328aa5c3f0aa3e8605ccb9c804bca74f16971e66c3d8e837d",
            ),
            LeafView::Str("div") => (
                126,
                "c27ad320963723de88b62f1164e7d2e7adc4ed6e2a06671389d8f466500cf52c",
            ),
            LeafView::Str("mod") => (
                128,
                "33f74582cffc626075ad2b6766771c960fbe2e1b32a60ffc467119d009099b93",
            ),
            _ => return Ok(false),
        }
    } else {
        return Ok(false);
    };
    if !extern_attribute_matches(environment, requested, true, externs, visited, limits)? {
        return Ok(false);
    }
    closure_matches(
        environment,
        requested,
        externs,
        visited,
        limits,
        None,
        model,
    )
}

fn closure_matches(
    environment: &Environment,
    requested: &Name,
    externs: &mut Option<fln_elab::externs::ExternTable>,
    visited: &mut usize,
    limits: IngressLimits,
    expected: Option<&HashMap<Name, &str>>,
    (source_count, source_digest): SourceModel,
) -> Result<bool, IngressError> {
    let mut pinned = expected.is_some();
    let mut digests = Vec::new();
    digests
        .try_reserve_exact(source_count)
        .map_err(|_| allocation(source_count))?;
    let mut pending = Vec::new();
    push(&mut pending, requested.clone(), visited, limits)?;
    let mut complete = HashSet::new();
    let mut expressions_seen = HashSet::new();
    while let Some(label) = pending.pop() {
        charge_catalog_node(visited, limits)?;
        if complete.contains(&label) {
            continue;
        }
        complete
            .try_reserve(1)
            .map_err(|_| allocation(complete.len().saturating_add(1)))?;
        complete.insert(label.clone());
        let digest = environment
            .decl_digest(&label)
            .ok_or(IngressError::UnsupportedNode {
                kind: "native scalar dependency is absent",
            })?;
        if pinned {
            pinned = expected
                .and_then(|rows| rows.get(&label))
                .is_some_and(|expected_digest| digest.to_hex() == *expected_digest);
        }
        if complete.len() <= source_count {
            digests.push(digest);
        } else if !pinned {
            return Ok(false);
        }
        // The selected root extern takes precedence over its opaque fallback.
        // Its logical helpers are comparison data, never executable bodies.
        // A conflicting explicit ABI must still not inherit native authority.
        check_selected_extern_attribute(environment, &label, externs, visited, limits)?;
        let info = environment.find(&label).expect("existing hash model entry");
        let mut expressions = Vec::new();
        push(
            &mut expressions,
            &info.constant_val().type_,
            visited,
            limits,
        )?;
        let group = match info {
            ConstantInfo::Defn(value) => {
                push(&mut expressions, &value.value, visited, limits)?;
                value.all.as_slice()
            }
            ConstantInfo::Opaque(value) => {
                push(&mut expressions, &value.value, visited, limits)?;
                value.all.as_slice()
            }
            ConstantInfo::Thm(value) => {
                push(&mut expressions, &value.value, visited, limits)?;
                value.all.as_slice()
            }
            ConstantInfo::Induct(value) => {
                for constructor in &value.ctors {
                    push(&mut pending, constructor.clone(), visited, limits)?;
                }
                value.all.as_slice()
            }
            ConstantInfo::Ctor(value) => {
                push(&mut pending, value.induct.clone(), visited, limits)?;
                &[]
            }
            ConstantInfo::Rec(value) => {
                for rule in &value.rules {
                    push(&mut pending, rule.ctor.clone(), visited, limits)?;
                    push(&mut expressions, &rule.rhs, visited, limits)?;
                }
                value.all.as_slice()
            }
            ConstantInfo::Axiom(_) | ConstantInfo::Quot(_) => &[],
        };
        for member in group {
            push(&mut pending, member.clone(), visited, limits)?;
        }
        while let Some(expression) = expressions.pop() {
            charge_catalog_node(visited, limits)?;
            if expressions_seen.contains(&expression.allocation_identity()) {
                continue;
            }
            expressions_seen
                .try_reserve(1)
                .map_err(|_| allocation(expressions_seen.len().saturating_add(1)))?;
            expressions_seen.insert(expression.allocation_identity());
            match expression.node() {
                ExprNode::Const { name, .. } => {
                    push(&mut pending, name.clone(), visited, limits)?;
                }
                ExprNode::App { f, a } => {
                    push(&mut expressions, f, visited, limits)?;
                    push(&mut expressions, a, visited, limits)?;
                }
                ExprNode::Lam {
                    binder_type, body, ..
                }
                | ExprNode::ForallE {
                    binder_type, body, ..
                } => {
                    push(&mut expressions, binder_type, visited, limits)?;
                    push(&mut expressions, body, visited, limits)?;
                }
                ExprNode::LetE {
                    type_, value, body, ..
                } => {
                    push(&mut expressions, type_, visited, limits)?;
                    push(&mut expressions, value, visited, limits)?;
                    push(&mut expressions, body, visited, limits)?;
                }
                ExprNode::Proj {
                    struct_name, expr, ..
                } => {
                    push(&mut pending, struct_name.clone(), visited, limits)?;
                    push(&mut expressions, expr, visited, limits)?;
                }
                ExprNode::MData { expr, .. } => {
                    push(&mut expressions, expr, visited, limits)?;
                }
                _ => {}
            }
        }
    }
    if pinned || complete.len() != source_count {
        return Ok(pinned);
    }
    // Shared expression allocations can change the order of discovery.
    // The bounded, fixed-width digest sequence is independent of sharing.
    digests.sort_unstable();
    let mut hasher = DomainHasher::new(Domain::ArtifactClosureComponent);
    hasher.update(b"fln.native-prelude-closure/1\0");
    for digest in digests {
        charge_catalog_node(visited, limits)?;
        hasher.update(&digest.0);
    }
    Ok(hasher.finalize().to_hex() == source_digest)
}
