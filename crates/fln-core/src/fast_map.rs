//! Hash tables for keys that need no keyed hash.
//!
//! The standard table hashes with a secret key, so that nobody can choose keys that collide. That
//! buys nothing for the address of a node, which no source file chooses, and nothing for a
//! [`Name`] or an [`Expr`], which hash as the 64 bits they carry: two of them that collide there
//! collide under every key. The tables here multiply the words of a key and fold the halves of the
//! product.
//!
//! The order of iteration is as arbitrary as in the standard table.
//!
//! [`Name`]: crate::name::Name
//! [`Expr`]: crate::expr::Expr

use std::collections::{HashMap, HashSet};
use std::hash::{BuildHasherDefault, Hasher};

pub type FastMap<K, V> = HashMap<K, V, BuildHasherDefault<FastHasher>>;
pub type FastSet<K> = HashSet<K, BuildHasherDefault<FastHasher>>;

#[derive(Default)]
pub struct FastHasher(u64);

impl FastHasher {
    #[inline]
    fn mix(&mut self, word: u64) {
        let (low, high) = (self.0 ^ word).carrying_mul(0x9e37_79b9_7f4a_7c15, 0);
        self.0 = low ^ high;
    }
}

impl Hasher for FastHasher {
    #[inline]
    fn finish(&self) -> u64 {
        self.0
    }

    fn write(&mut self, bytes: &[u8]) {
        let (chunks, rest) = bytes.as_chunks::<8>();
        for chunk in chunks {
            self.mix(u64::from_le_bytes(*chunk));
        }
        if !rest.is_empty() {
            let mut tail = [0u8; 8];
            tail[..rest.len()].copy_from_slice(rest);
            self.mix(u64::from_le_bytes(tail));
        }
    }

    #[inline]
    fn write_u8(&mut self, value: u8) {
        self.mix(u64::from(value));
    }

    #[inline]
    fn write_u32(&mut self, value: u32) {
        self.mix(u64::from(value));
    }

    #[inline]
    fn write_u64(&mut self, value: u64) {
        self.mix(value);
    }

    #[inline]
    fn write_usize(&mut self, value: usize) {
        self.mix(value as u64);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::hash::BuildHasher;

    /// Keys that differ only in high bits, or are all multiples of a power of two, still spread
    /// over the slots of a table and over its tags.
    #[test]
    fn regular_keys_spread() {
        let build = BuildHasherDefault::<FastHasher>::default();
        for step in [1u64, 16, 64, 4096, 1 << 20, 1 << 32, 1 << 40] {
            let hashes: Vec<u64> = (0..1024u64).map(|at| build.hash_one(at * step)).collect();
            for shift in [0, 57] {
                let slots: HashSet<u64> = hashes.iter().map(|hash| (hash >> shift) % 128).collect();
                assert!(
                    slots.len() > 100,
                    "step {step}, shift {shift}: {}",
                    slots.len()
                );
            }
        }
    }
}
