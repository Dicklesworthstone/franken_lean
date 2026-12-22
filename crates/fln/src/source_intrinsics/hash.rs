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
// Each entry digest includes its declaration name, type, body and safety.
// Original and borrowed-binder builds share the same closure size. Nested
// proof abstraction can increase it. Bind the new count and digest together,
// retaining every theorem in the walk and every extern check.
type SourceModel = (usize, [&'static str; 2], Option<(usize, &'static str)>);
const SOURCE_MIX: SourceModel = (
    103,
    [
        "d31268b6943aba7e3a191189618e2fbc752e8eb10a8a46bee5e4ff7a1ef03242",
        "010f2d01a09f6290db097da9a4a01bad3635ea21fe8ebae68c5578b6b5811eec",
    ],
    None,
);
const SOURCE_STRING: SourceModel = (
    272,
    [
        "d647b7dbb2259250bc46a4fb0d272ad21c61b6b67c4cbeef78cc6ce829537330",
        "cdc4ea908608f90449f2cd4d4b3f107f57b843b5983ae1c4ae0ee5844f49a051",
    ],
    Some((
        274,
        "d5d1c68cc7d25df0df80c84035ed79ae6085090e3f9ac3e611cf4ab8b9198d1f",
    )),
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
    let model = if requested == &Name::from_components(["String", "hash"]) {
        SOURCE_STRING
    } else if requested == &Name::from_components(["String", "utf8ByteSize"]) {
        (
            265,
            [
                "bf1fc000293346c07e73ee6219f419809b5375f6ae42407954f3f17e5aeda4b5",
                "b3abea85c0fd73ba36f72979b672b5d898529aadcfbb3659bf57e126b84b773d",
            ],
            Some((
                267,
                "53a02f36512eb778f7be3ae18d7a88bd558572ee274fe015ea0ae917a9156ecf",
            )),
        )
    } else if requested == &Name::from_components(["String", "ofList"]) {
        (
            260,
            [
                "8c43270192fdbb2b5c6430a92588f0b451707d3638d92a18a398b92aa7e6605d",
                "fab0cb911ced6569019a490c12082963c6cfc263513d1d18ba5eeafb2e7dcde4",
            ],
            Some((
                262,
                "209156bf5105cdcaa23291cb3be5adba9ca199e838dbe96b3b03d4d54cc20908",
            )),
        )
    } else if requested.parent() == Name::from_components(["Nat"]) {
        match requested.leaf_view() {
            LeafView::Str("beq") => (
                16,
                [
                    "3868dca15836b6acf083e1486220dffa4d1000465619b1fffa0aaf00a11200ee",
                    "63bf7aafbd75dd08d869eda9a8ffcb926e1fd81dcdeace67f9ca15a1b3498541",
                ],
                None,
            ),
            LeafView::Str("ble") => (
                16,
                [
                    "27f59ed428f73a0c43fb12e093627fad81971f9807f307a9768806ffd3b55878",
                    "019754e8dacd0d8686e3a905602b2ffa4141c553ff44c04a715b0c541648f0db",
                ],
                None,
            ),
            LeafView::Str("mul") => (
                19,
                [
                    "3f7cdc48c8e88e736132fb03e8f0f16d647ada46b83790298180b37a258a327f",
                    "7a0b2129c1ef8a93f08c98f88db47532b909d554fbe84fc7bd616e7bafc497d0",
                ],
                None,
            ),
            LeafView::Str("sub") => (
                18,
                [
                    "74a5b00ddec754458e3229dd1a961639ce4fc7df91a260383efe04e4927fd40a",
                    "9fcfc639aeddc9e2cdcabd1894643552d7b03e876fe39be3e9ea1435386c7cff",
                ],
                None,
            ),
            LeafView::Str("pow") => (
                21,
                [
                    "beaefa34d4dcb1886b7546aa28626911853310890692e9b1e295b9a4d0cc9100",
                    "4a965f044d7c68bc8a2e53d33789780784d7a315bd7401d7219ae0b769d43675",
                ],
                None,
            ),
            LeafView::Str("div") => (
                125,
                [
                    "44a50557c928c889261f4d7d840cc0495318fe82565662b65c3332722dca8e9c",
                    "40a5f50078646835741f6ac558de196c6b6e0f426f59330fe946827628cb5df6",
                ],
                Some((
                    126,
                    "758389c33e8a63ba4594b5e0f06d7724d79042b9d832d07d1241c74cbe46642b",
                )),
            ),
            LeafView::Str("mod") => (
                127,
                [
                    "3c1e22ae071a7894441aae178c18de18111b86dc6df1a0ebe0627627bd2e258f",
                    "769baf5f5998bc772d62f18945f8f4cc49a8667de65217a14b85085a147f9c85",
                ],
                Some((
                    128,
                    "89f04d832c32bae94f4d5d5fda4561d95c23cb4ecde3845962c5f13cb73e454c",
                )),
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
    (source_count, source_digests, proofs): SourceModel,
) -> Result<bool, IngressError> {
    let maximum = proofs.map_or(source_count, |(count, _)| source_count.max(count));
    let mut pinned = expected.is_some();
    let mut digests = Vec::new();
    digests
        .try_reserve_exact(maximum)
        .map_err(|_| allocation(maximum))?;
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
        if complete.len() <= maximum {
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
    let count = complete.len();
    let proof_digest = proofs.filter(|(size, _)| *size == count);
    if pinned || (count != source_count && proof_digest.is_none()) {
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
    let digest = hasher.finalize().to_hex();
    Ok(
        (count == source_count && source_digests.contains(&digest.as_str()))
            || proof_digest.is_some_and(|(_, expected)| digest == expected),
    )
}
