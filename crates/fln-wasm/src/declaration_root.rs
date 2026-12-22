//! The declaration root of `pmap-merkle/2`, computed from the declarations alone.
//!
//! The producer keeps this root up to date inside `fln-env`'s persistent map. A judge that called
//! that code would repeat any mistake in it, so this is a second implementation of the layout: a
//! 32-way trie on the name's 64-bit hash, five bits per level, lowest bits first, whose leaf sits
//! at the first level where every name left has the same hash.

use std::collections::BTreeMap;

use fln_core::name::Name;
use fln_hash::canon::{CanonWriter, Canonical};
use fln_hash::domain::{Digest, Domain, DomainHasher};

const LEAF: u8 = 0x00;
const BRANCH: u8 = 0x01;
const EMPTY: u8 = 0x02;
const EMPTY_QUARTER: u8 = 0x03;
const QUARTER: u8 = 0x04;
/// A branch with at most four children lists them directly, without quarters.
const SMALL_BRANCH: u8 = 0x05;

type Entry<'a> = (&'a Name, &'a Digest);

pub(crate) fn declaration_root(decls: &BTreeMap<Name, Digest>) -> Digest {
    if decls.is_empty() {
        return node(&[EMPTY], &[]);
    }
    subtree(decls.iter().collect(), 0)
}

/// The digest of the entries below one trie position. They stay in name order throughout.
fn subtree(entries: Vec<Entry<'_>>, shift: u32) -> Digest {
    let hash = entries[0].0.hash();
    if entries.iter().all(|(name, _)| name.hash() == hash) {
        return leaf(hash, &entries);
    }
    // Two different 64-bit hashes differ in the group at shift 60 or an earlier one.
    let mut groups: [Vec<Entry<'_>>; 32] = Default::default();
    for entry in entries {
        groups[((entry.0.hash() >> shift) & 31) as usize].push(entry);
    }
    let children = groups.map(|group| (!group.is_empty()).then(|| subtree(group, shift + 5)));
    let bitmap = (0..32)
        .filter(|&index| children[index].is_some())
        .fold(0u32, |bits, index| bits | 1 << index);
    let present = |range: std::ops::Range<usize>| -> Vec<Digest> {
        children[range].iter().flatten().copied().collect()
    };
    let head = |tag: u8| -> Vec<u8> {
        let mut head = vec![tag];
        head.extend_from_slice(&bitmap.to_le_bytes());
        head
    };
    if bitmap.count_ones() <= 4 {
        return node(&head(SMALL_BRANCH), &present(0..32));
    }
    let quarters: Vec<Digest> = (0..4)
        .map(|quarter| {
            let bits = bitmap.to_le_bytes()[quarter];
            if bits == 0 {
                node(&[EMPTY_QUARTER], &[])
            } else {
                let digests = present(quarter * 8..quarter * 8 + 8);
                node(&[QUARTER, quarter as u8, bits], &digests)
            }
        })
        .collect();
    node(&head(BRANCH), &quarters)
}

fn leaf(hash: u64, entries: &[Entry<'_>]) -> Digest {
    let mut hasher = DomainHasher::new(Domain::LogicalRootPmapMerkle);
    hasher.update(&[LEAF]);
    hasher.update(&hash.to_le_bytes());
    for (name, digest) in entries {
        // The canonical body alone, without its schema header.
        let mut writer = CanonWriter::new();
        name.write_body(&mut writer);
        let bytes = writer.into_bytes();
        hasher.update(&(bytes.len() as u64).to_le_bytes());
        hasher.update(&bytes);
        hasher.update(&digest.0);
    }
    hasher.update(&(entries.len() as u64).to_le_bytes());
    hasher.finalize()
}

fn node(head: &[u8], children: &[Digest]) -> Digest {
    let mut hasher = DomainHasher::new(Domain::LogicalRootPmapMerkle);
    hasher.update(head);
    for child in children {
        hasher.update(&child.0);
    }
    hasher.finalize()
}

#[cfg(test)]
mod tests {
    use super::*;
    use fln_core::options::KVMap;
    use fln_env::environment::PmapMerkleRootBuilder;
    use fln_hash::domain::hash;
    use fln_hash::root::{LogicalRoot, pmap_merkle_logical_root};

    fn ours(decls: &BTreeMap<Name, Digest>) -> LogicalRoot {
        let root = declaration_root(decls);
        pmap_merkle_logical_root(decls.len(), root, 0, [], Some(&KVMap::new()))
    }

    fn producers(decls: &BTreeMap<Name, Digest>) -> LogicalRoot {
        let mut builder = PmapMerkleRootBuilder::new();
        // Another order than ours: the producer's root must not depend on it.
        for (name, digest) in decls.iter().rev() {
            builder.add_decl(name, *digest);
        }
        builder.set_options(&KVMap::new());
        builder.finalize()
    }

    /// `count` names, every fifth one sharing its 64-bit hash with two others: a component too
    /// large for `u64` hashes like 17.
    fn declarations(count: u64) -> BTreeMap<Name, Digest> {
        let mut decls = BTreeMap::new();
        for index in 0..count {
            let base = Name::from_components(["Decl", &format!("d{index}")]);
            let digest = |salt: u8| {
                hash(
                    Domain::DeclContent,
                    &[&index.to_le_bytes()[..], &[salt]].concat(),
                )
            };
            if index % 5 == 0 {
                decls.insert(Name::num(base.clone(), 17), digest(1));
                decls.insert(Name::num_overflowing(base.clone(), u64::MAX), digest(2));
                decls.insert(Name::num_overflowing(base.clone(), 3), digest(3));
            }
            if index % 7 == 0 {
                // Encodings on both sides of the producer's 256-byte buffer, alone and sharing a
                // hash, and a name with more components than its inline list holds.
                let long = Name::str(base.clone(), "x".repeat(200 + index as usize % 60));
                decls.insert(Name::num(long.clone(), 17), digest(4));
                decls.insert(Name::num_overflowing(long.clone(), 9), digest(5));
                decls.insert(long, digest(6));
                let deep = (0..14).fold(base.clone(), Name::num);
                decls.insert(deep, digest(7));
            }
            decls.insert(base, digest(0));
        }
        decls
    }

    #[test]
    fn the_judges_root_equals_the_producers_at_every_trie_shape() {
        // Empty, one leaf, small and quartered branches, several levels, shared hashes.
        for count in (0..40).chain([64, 200, 1_100, 5_000]) {
            let decls = declarations(count);
            assert_eq!(ours(&decls), producers(&decls), "{count}");
        }
    }

    #[test]
    fn a_changed_missing_or_renamed_declaration_changes_the_root() {
        let decls = declarations(200);
        let root = ours(&decls);
        for name in decls.keys() {
            let mut changed = decls.clone();
            changed.get_mut(name).unwrap().0[31] ^= 1;
            assert_ne!(ours(&changed), root, "changed {name:?}");
            let mut missing = decls.clone();
            let digest = missing.remove(name).unwrap();
            assert_ne!(ours(&missing), root, "missing {name:?}");
            missing.insert(Name::str(name.clone(), "renamed"), digest);
            assert_ne!(ours(&missing), root, "renamed {name:?}");
        }
    }
}
