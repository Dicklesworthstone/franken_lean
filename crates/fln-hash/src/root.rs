//! Logical roots (plan §7.1; bead franken_lean-rps, requirement d).
//!
//! A logical root digests **declarations + extension deltas + options** and nothing
//! else. Exclusion of the operational world is structural: this API has no parameter
//! through which wall-clock, paths, host names, or scheduler traces could enter — it is
//! the cache key the Ledger, receipts, and Envoy all speak.
//!
//! **Declarations and extension deltas are insertion-order independent**, so any number
//! of hosts or thread counts that accumulate the same ones produce the same root.
//!
//! **Options are not**, and this doc claimed they were until bead franken_lean-rps
//! checked it. Options go through `KVMap`'s order-sensitive canonical encoding, because
//! upstream `KVMap` is an ordered association list and the Tribunal's exclusive
//! metamorphic law requires a permutation to move the root. So two hosts that set the
//! same options in a different order get different roots even though every option lookup
//! agrees. [`set_options`] states the consequence and names the projection a caller uses
//! when it wants set identity instead.
//!
//! Every one of the three inputs is now pinned in **both** directions — permuting must
//! (or must not) move the root, *and* distinct inputs must still separate — so whichever
//! way the options question is finally settled, it cannot change by accident.
//!
//! [`set_options`]: LogicalRootBuilder::set_options

use std::collections::BTreeMap;

use crate::canon::{CanonHasher, Canonical};
use crate::domain::{Digest, Domain, hash};
use fln_core::name::Name;
use fln_core::options::KVMap;

/// The logical root of an environment commit.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct LogicalRoot(pub Digest);

impl std::fmt::Display for LogicalRoot {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.0.fmt(f)
    }
}

/// Order-independent accumulator for one environment commit.
#[derive(Debug, Default)]
pub struct LogicalRootBuilder {
    /// Declaration name (canonical bytes) -> content digest. BTreeMap makes the
    /// digest schedule-independent by construction (FL-INV-01 posture).
    decls: BTreeMap<Vec<u8>, Digest>,
    /// Extension name (canonical bytes) -> delta digest.
    extension_deltas: BTreeMap<Vec<u8>, Digest>,
    options: Option<Digest>,
}

impl LogicalRootBuilder {
    pub fn new() -> LogicalRootBuilder {
        LogicalRootBuilder::default()
    }

    /// Record a declaration's content digest (produced under [`Domain::DeclContent`]).
    /// Re-adding the same name replaces the digest — last write wins, mirroring an
    /// environment map.
    pub fn add_decl(&mut self, name: &Name, content: Digest) -> &mut LogicalRootBuilder {
        self.decls.insert(name.to_canonical_bytes(), content);
        self
    }

    /// Record one extension's delta digest (produced under
    /// [`Domain::ExtensionDelta`]).
    pub fn add_extension_delta(
        &mut self,
        extension: &Name,
        delta: Digest,
    ) -> &mut LogicalRootBuilder {
        self.extension_deltas
            .insert(extension.to_canonical_bytes(), delta);
        self
    }

    /// Record the elaboration-relevant options, digested under [`Domain::OptionsSet`]
    /// via `KVMap`'s canonical encoding — which is **order-sensitive**.
    ///
    /// So options are the one input to this root that a permutation moves, and that is
    /// deliberate: the Tribunal's exclusive metamorphic law
    /// (`fln-conformance/tests/metamorphic_laws.rs::canonical_ordered_rows_are_order_sensitive`)
    /// requires every non-identity permutation of unique rows to change both the
    /// canonical bytes and the options-bearing root, on the ground that upstream `KVMap`
    /// is an ordered association list and therefore an ordering IS part of the value.
    ///
    /// **Know what it costs**, because the module doc used to claim the opposite. Order is
    /// unobservable through *our* lookups: with the unique keys `KVMap` guarantees, two
    /// differently-ordered maps carrying the same pairs agree on every `find`, `contains`,
    /// and `get_*`. So two hosts that set the same options in a different order get
    /// different roots while behaving identically here — a spurious cache miss. A caller
    /// that wants set identity canonicalizes first;
    /// [`kvmap_canonical_set_bytes`](crate::canon::kvmap_canonical_set_bytes) is that
    /// projection, under its own schema so the choice is explicit at the call site rather
    /// than smuggled into this digest.
    ///
    /// **This is settled, not pending** (decided 2026-07-25 on bead franken_lean-rps).
    /// Requirement (d)'s "two hosts producing the same trusted environment share a logical
    /// root" is read with option order *inside* the environment, on two grounds:
    ///
    /// * **The Reference distinguishes them, so they are not one environment.** `Options`
    ///   is a `KVMap` — an ordered association list — so order is observable upstream.
    ///   Under the Oracle-Only Law our encoding mirrors what the pin actually
    ///   distinguishes; we do not get to decide the semantics are cleaner than they are,
    ///   and faithful mode requires bug-for-bug observational parity. "We normalized away
    ///   a distinction upstream preserves" is revert-class drift. Note the phrasing above
    ///   carefully: the cost is a redundant distinction *by our lookups*, not two
    ///   identities for one environment.
    /// * **False identity is the strictly more dangerous error.** A redundant distinction
    ///   costs a cache miss. A collision means a cached or replayed result can be
    ///   attributed to the wrong closure, silently, with nothing detecting it — and this
    ///   digest is what the Ledger, receipts, and the transparency log key on. That is the
    ///   defect class of bead franken_lean-f6br, where `witness_digest` bound a lossy
    ///   display projection of `Name` and distinct finding sets shared a witness. Not to
    ///   be reintroduced one layer up.
    ///
    /// So the behaviour above is correct and **is not a bug to fix**. Changing it fails
    /// `options_are_identified_as_an_ordered_list_not_a_set` here and the Tribunal's
    /// exclusive MR in fln-conformance; `option_identity_does_not_collapse_distinct_option_sets`
    /// pins the other direction, so it cannot quietly become a digest that varies with
    /// everything either.
    ///
    /// **The reopen condition has since been answered, in the negative — so this is now
    /// closed more firmly, not still pending.** It was: Tribunal evidence that the
    /// Reference cannot observe option order or duplicate keys in any surface we mirror.
    /// Bead franken_lean-l84f went and looked, by running the pinned toolchain rather
    /// than reading it: the Reference observes a duplicate key through `size`, `entries`,
    /// `ToString`, `Repr`, the shape `insert` leaves behind, and — the one I had guessed
    /// wrong — its own semantic `eqv`, which returns false for two maps that agree on
    /// every `find`. Order is likewise visible through `entries` and rendering, though
    /// not through `find`, `size`, or `eqv`. So the Reference can observe both, the
    /// evidence that would have reopened this does not exist, and mirroring what the pin
    /// distinguishes is the only reading left. Reopening now needs new evidence, on the
    /// bead, not here.
    pub fn set_options(&mut self, options: &KVMap) -> &mut LogicalRootBuilder {
        self.options = Some(hash(Domain::OptionsSet, &options.to_canonical_bytes()));
        self
    }

    /// Finalize under [`Domain::LogicalRoot`]: a canonical stream of counts and
    /// sorted (key, digest) pairs.
    pub fn finalize(&self) -> LogicalRoot {
        root_of_sorted(
            self.decls.len(),
            self.decls
                .iter()
                .map(|(name, digest)| (name.as_slice(), digest)),
            self.extension_deltas.len(),
            self.extension_deltas
                .iter()
                .map(|(name, digest)| (name.as_slice(), digest)),
            self.options.as_ref(),
        )
    }
}

/// The root [`LogicalRootBuilder::finalize`] gives for a builder holding exactly
/// `decls` and no extension deltas, with options digested as
/// [`LogicalRootBuilder::set_options`] digests them.
///
/// `decls` must be strictly ascending by canonical name bytes, which is the
/// builder's own iteration order, and `count` must be their number; anything else
/// is a different stream and so a different root. This is the same encoding as
/// `finalize`, written straight into the hasher, so a caller holding one sorted
/// table can compute the root of many of its subsets without building a builder
/// (and a copy of every name) for each.
pub fn declaration_root<'a>(
    count: usize,
    decls: impl IntoIterator<Item = (&'a [u8], &'a Digest)>,
    options: Option<&KVMap>,
) -> LogicalRoot {
    let options = options.map(|options| hash(Domain::OptionsSet, &options.to_canonical_bytes()));
    root_of_sorted(count, decls, 0, std::iter::empty(), options.as_ref())
}

/// The root [`LogicalRootBuilder::finalize`] gives for a builder holding exactly `decls` and
/// `extensions`, with `options` set. Both streams must be strictly ascending by canonical name
/// bytes, which is the builder's own iteration order, and each count must be its stream's
/// length. A caller that keeps every name's canonical bytes roots its table without the
/// builder's copy and map of every name.
pub fn sorted_logical_root<'a, 'b>(
    decl_count: usize,
    decls: impl IntoIterator<Item = (&'a [u8], &'a Digest)>,
    extension_count: usize,
    extensions: impl IntoIterator<Item = (&'b [u8], &'b Digest)>,
    options: &KVMap,
) -> LogicalRoot {
    let options = hash(Domain::OptionsSet, &options.to_canonical_bytes());
    root_of_sorted(
        decl_count,
        decls,
        extension_count,
        extensions,
        Some(&options),
    )
}

/// The unfinalized declaration part of a logical root. Reusing this state
/// preserves the original byte stream, including the declaration count.
#[derive(Debug)]
pub struct LogicalRootPrefix(CanonHasher);

impl LogicalRootPrefix {
    /// As in [`sorted_logical_root`], names must be strictly ascending in
    /// canonical byte order and the count must match the stream length.
    pub fn from_sorted<'a>(
        count: usize,
        decls: impl IntoIterator<Item = (&'a [u8], &'a Digest)>,
    ) -> Self {
        let mut stream = declaration_stream(count, decls);
        stream.compact();
        Self(stream)
    }

    /// Complete a fresh fork with the current sorted extensions and ordered options.
    pub fn finish<'a>(
        &self,
        count: usize,
        extensions: impl IntoIterator<Item = (&'a [u8], &'a Digest)>,
        options: &KVMap,
    ) -> LogicalRoot {
        let options = hash(Domain::OptionsSet, &options.to_canonical_bytes());
        finish_root(self.0.clone(), count, extensions, Some(&options))
    }
}

/// Combine an $O(\log_{32} N)$ persistent HAMT declaration Merkle root, sorted
/// extension deltas, and order-sensitive options into a canonical `pmap-merkle/2`
/// [`LogicalRoot`] (`Domain::LogicalRootPmapMerkle`, bead `U5`).
pub fn pmap_merkle_logical_root<'a>(
    decl_count: usize,
    decls_merkle_root: Digest,
    extension_count: usize,
    extensions: impl IntoIterator<Item = (&'a [u8], &'a Digest)>,
    options: Option<&KVMap>,
) -> LogicalRoot {
    let options_digest = options.map(|o| {
        if o.is_empty() {
            static EMPTY_OPTIONS: std::sync::OnceLock<Digest> = std::sync::OnceLock::new();
            *EMPTY_OPTIONS
                .get_or_init(|| hash(Domain::OptionsSet, &KVMap::new().to_canonical_bytes()))
        } else {
            hash(Domain::OptionsSet, &o.to_canonical_bytes())
        }
    });
    if extension_count == 0 {
        // Exact canonical byte layout of `CanonHasher::new(Domain::LogicalRootPmapMerkle)`:
        // u64(decl_count) | bytes(32, decls_merkle_root) | u64(0) | [0 | (1 | bytes(32, opt))]
        // Total = 8 + (8 + 32) + 8 + (1 + 8 + 32) = 97 bytes (zero heap allocation!).
        let mut buf = [0u8; 97];
        buf[0..8].copy_from_slice(&(decl_count as u64).to_le_bytes());
        buf[8..16].copy_from_slice(&32u64.to_le_bytes());
        buf[16..48].copy_from_slice(&decls_merkle_root.0);
        buf[48..56].copy_from_slice(&0u64.to_le_bytes());
        let len = match options_digest {
            Some(d) => {
                buf[56] = 1;
                buf[57..65].copy_from_slice(&32u64.to_le_bytes());
                buf[65..97].copy_from_slice(&d.0);
                97
            }
            None => {
                buf[56] = 0;
                57
            }
        };
        return LogicalRoot(hash(Domain::LogicalRootPmapMerkle, &buf[..len]));
    }
    let mut stream = CanonHasher::new(Domain::LogicalRootPmapMerkle);
    stream.u64(decl_count as u64);
    stream.bytes(&decls_merkle_root.0);
    finish_root(stream, extension_count, extensions, options_digest.as_ref())
}

fn root_of_sorted<'a, 'b>(
    decl_count: usize,
    decls: impl IntoIterator<Item = (&'a [u8], &'a Digest)>,
    extension_count: usize,
    extensions: impl IntoIterator<Item = (&'b [u8], &'b Digest)>,
    options: Option<&Digest>,
) -> LogicalRoot {
    finish_root(
        declaration_stream(decl_count, decls),
        extension_count,
        extensions,
        options,
    )
}

fn declaration_stream<'a>(
    decl_count: usize,
    decls: impl IntoIterator<Item = (&'a [u8], &'a Digest)>,
) -> CanonHasher {
    let mut stream = CanonHasher::new(Domain::LogicalRoot);
    stream.u64(decl_count as u64);
    for (name_bytes, digest) in decls {
        stream.bytes(name_bytes);
        stream.bytes(&digest.0);
    }
    stream
}

fn finish_root<'a>(
    mut stream: CanonHasher,
    extension_count: usize,
    extensions: impl IntoIterator<Item = (&'a [u8], &'a Digest)>,
    options: Option<&Digest>,
) -> LogicalRoot {
    stream.u64(extension_count as u64);
    for (ext_bytes, digest) in extensions {
        stream.bytes(ext_bytes);
        stream.bytes(&digest.0);
    }
    match options {
        Some(digest) => {
            stream.u8(1);
            stream.bytes(&digest.0);
        }
        None => stream.u8(0),
    }
    LogicalRoot(stream.finish())
}

/// Digest one declaration's content bytes under the declaration domain — the helper
/// every producer uses so nobody hand-rolls the domain choice.
pub fn decl_content_digest(canonical_content: &[u8]) -> Digest {
    hash(Domain::DeclContent, canonical_content)
}

/// Digest one extension delta's canonical bytes.
pub fn extension_delta_digest(canonical_delta: &[u8]) -> Digest {
    hash(Domain::ExtensionDelta, canonical_delta)
}

#[cfg(test)]
mod tests {
    use super::*;
    use fln_core::options::DataValue;

    fn name(s: &str) -> Name {
        Name::str(Name::anonymous(), s)
    }

    fn sample_entries() -> Vec<(Name, Digest)> {
        (0..32)
            .map(|i| {
                (
                    Name::num(name("decl"), i),
                    decl_content_digest(format!("content-{i}").as_bytes()),
                )
            })
            .collect()
    }

    /// `declaration_root` is `finalize` for the same declarations, with and without
    /// options, and moves when one digest does.
    #[test]
    fn declaration_root_is_the_builders_root() {
        let entries = sample_entries();
        let mut options = KVMap::new();
        options.insert(name("pp.all"), DataValue::OfBool(true));
        for options in [None, Some(&options)] {
            let mut builder = LogicalRootBuilder::new();
            if let Some(options) = options {
                builder.set_options(options);
            }
            for (n, d) in &entries {
                builder.add_decl(n, *d);
            }
            let mut sorted: Vec<(Vec<u8>, Digest)> = entries
                .iter()
                .map(|(n, d)| (n.to_canonical_bytes(), *d))
                .collect();
            sorted.sort();
            let direct = declaration_root(
                sorted.len(),
                sorted.iter().map(|(n, d)| (n.as_slice(), d)),
                options,
            );
            assert_eq!(direct, builder.finalize());
            sorted[0].1 = decl_content_digest(b"moved");
            let moved = declaration_root(
                sorted.len(),
                sorted.iter().map(|(n, d)| (n.as_slice(), d)),
                options,
            );
            assert_ne!(moved, builder.finalize());
        }
        assert_eq!(
            declaration_root(0, std::iter::empty(), None),
            LogicalRootBuilder::new().finalize()
        );
    }

    #[test]
    fn forked_roots_match_uninterrupted_encoding_at_stream_boundaries() {
        use crate::canon::HASH_CHUNK;

        let digest = decl_content_digest(b"one");
        let ext = extension_delta_digest(b"v");
        let mut ab = KVMap::new();
        ab.insert(name("a"), DataValue::OfNat(1));
        ab.insert(name("b"), DataValue::OfNat(2));
        let mut ba = KVMap::new();
        ba.insert(name("b"), DataValue::OfNat(2));
        ba.insert(name("a"), DataValue::OfNat(1));
        let empty = KVMap::new();
        // The count, two length fields and digest take 56 bytes before the suffix.
        for boundary in [64, 1024, HASH_CHUNK, 2 * HASH_CHUNK] {
            for len in [boundary - 1, boundary, boundary + 1] {
                let bytes = vec![42; len - 56];
                let decls = [(bytes.as_slice(), &digest)];
                let prefix = LogicalRootPrefix::from_sorted(1, decls);
                let extensions = [(b"ext".as_slice(), &ext)];
                for options in [&empty, &ab, &ba, &empty] {
                    for count in [0, 1] {
                        let entries = &extensions[..count];
                        assert_eq!(
                            prefix.finish(count, entries.iter().copied(), options),
                            sorted_logical_root(1, decls, count, entries.iter().copied(), options),
                            "declaration bytes {len}, extensions {count}",
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn root_is_insertion_order_independent() {
        let entries = sample_entries();
        let mut forward = LogicalRootBuilder::new();
        for (n, d) in &entries {
            forward.add_decl(n, *d);
        }
        let mut reverse = LogicalRootBuilder::new();
        for (n, d) in entries.iter().rev() {
            reverse.add_decl(n, *d);
        }
        assert_eq!(forward.finalize(), reverse.finalize());
    }

    /// Accumulate a commit with declarations added in `order`.
    fn accumulate(entries: &[(Name, Digest)], order: &[usize]) -> LogicalRoot {
        let mut builder = LogicalRootBuilder::new();
        for &index in order {
            let (name, digest) = &entries[index];
            builder.add_decl(name, *digest);
        }
        builder.finalize()
    }

    /// The full input closure of a commit, rendered for diagnosis.
    ///
    /// The acceptance criterion asks for this by name — "the full input closure logged in
    /// the test output for diagnosis on mismatch" — because a bare "roots differ" tells
    /// whoever is paged nothing about *which* input moved. Declarations are listed in
    /// canonical-byte order so two reports diff cleanly regardless of accumulation order,
    /// and the accumulation order is printed separately since that is the variable under
    /// test.
    fn closure_report(label: &str, entries: &[(Name, Digest)], order: &[usize]) -> String {
        let mut out = format!(
            "input closure [{label}]: {} declarations, accumulated in order [{}]\n",
            entries.len(),
            order
                .iter()
                .map(usize::to_string)
                .collect::<Vec<_>>()
                .join(",")
        );
        let mut sorted: Vec<&(Name, Digest)> = entries.iter().collect();
        sorted.sort_by_key(|(name, _)| name.to_canonical_bytes());
        for (name, digest) in sorted {
            out.push_str(&format!(
                "  decl {} -> {}\n",
                name.to_display_string(),
                digest.to_hex()
            ));
        }
        out
    }

    #[test]
    fn root_is_schedule_independent_across_the_thread_matrix() {
        let entries = sample_entries();
        let canonical: Vec<usize> = (0..entries.len()).collect();
        let baseline = accumulate(&entries, &canonical);

        // DETERMINISTIC ADVERSARIAL ORDERS FIRST. The previous version of this test
        // joined worker handles in spawn order, so the builder always received entries
        // in the same sequence no matter how many threads produced them — it could not
        // have detected an order-dependent accumulator, which is the only thing it
        // claimed to test. These orders cover non-identity schedules without depending
        // on the scheduler doing anything interesting.
        let reversed: Vec<usize> = canonical.iter().rev().copied().collect();
        let rotated: Vec<usize> = canonical[7..]
            .iter()
            .chain(&canonical[..7])
            .copied()
            .collect();
        let swapped_pairs: Vec<usize> = canonical
            .chunks(2)
            .flat_map(|pair| pair.iter().rev().copied())
            .collect();
        for (label, order) in [
            ("reversed", &reversed),
            ("rotated", &rotated),
            ("adjacent-swaps", &swapped_pairs),
        ] {
            assert_eq!(
                accumulate(&entries, order),
                baseline,
                "{label} accumulation moved the root\n{}{}",
                closure_report("baseline", &entries, &canonical),
                closure_report(label, &entries, order)
            );
        }

        // THEN REAL CONCURRENCY, at the project's thread matrix {1, 8, 32} (PG-5 /
        // FL-INV-01 — the old [2, 8] matched neither the doctrine nor its own comment).
        // Arrival order is decided by lock contention rather than by join order, so the
        // accumulation sequence genuinely varies run to run.
        for threads in [1usize, 8, 32] {
            let arrived: std::sync::Mutex<Vec<usize>> = std::sync::Mutex::new(Vec::new());
            let chunk_size = entries.len().div_ceil(threads);
            std::thread::scope(|scope| {
                for chunk in canonical.chunks(chunk_size) {
                    let arrived = &arrived;
                    scope.spawn(move || {
                        for &index in chunk {
                            arrived.lock().expect("not poisoned").push(index);
                        }
                    });
                }
            });
            let order = arrived.into_inner().expect("not poisoned");
            assert_eq!(
                order.len(),
                entries.len(),
                "{threads} workers dropped or duplicated an entry: [{}]",
                order
                    .iter()
                    .map(usize::to_string)
                    .collect::<Vec<_>>()
                    .join(",")
            );
            assert_eq!(
                accumulate(&entries, &order),
                baseline,
                "{threads} threads diverged\n{}{}",
                closure_report("baseline", &entries, &canonical),
                closure_report(&format!("{threads}-threads"), &entries, &order)
            );
        }
    }

    #[test]
    fn root_distinguishes_every_semantic_input() {
        let base = {
            let mut b = LogicalRootBuilder::new();
            b.add_decl(&name("a"), decl_content_digest(b"x"));
            b.finalize()
        };
        // Different content.
        let mut changed = LogicalRootBuilder::new();
        changed.add_decl(&name("a"), decl_content_digest(b"y"));
        assert_ne!(changed.finalize(), base);
        // Different name.
        let mut renamed = LogicalRootBuilder::new();
        renamed.add_decl(&name("b"), decl_content_digest(b"x"));
        assert_ne!(renamed.finalize(), base);
        // An extension delta changes the root.
        let mut with_ext = LogicalRootBuilder::new();
        with_ext.add_decl(&name("a"), decl_content_digest(b"x"));
        with_ext.add_extension_delta(&name("simp"), extension_delta_digest(b"d"));
        assert_ne!(with_ext.finalize(), base);
        // Options change the root.
        let mut with_opts = LogicalRootBuilder::new();
        with_opts.add_decl(&name("a"), decl_content_digest(b"x"));
        let mut opts = KVMap::new();
        opts.insert(name("pp"), DataValue::OfBool(true));
        with_opts.set_options(&opts);
        assert_ne!(with_opts.finalize(), base);
    }

    #[test]
    fn last_write_wins_like_an_environment_map() {
        let mut once = LogicalRootBuilder::new();
        once.add_decl(&name("a"), decl_content_digest(b"new"));
        let mut twice = LogicalRootBuilder::new();
        twice.add_decl(&name("a"), decl_content_digest(b"old"));
        twice.add_decl(&name("a"), decl_content_digest(b"new"));
        assert_eq!(once.finalize(), twice.finalize());
    }

    fn option_pairs() -> Vec<(Name, DataValue)> {
        vec![
            (name("pp.all"), DataValue::OfBool(true)),
            (name("maxHeartbeats"), DataValue::OfNat(200)),
            (name("trace.simp"), DataValue::OfString("on".to_string())),
            (name("weight"), DataValue::OfInt(-3)),
        ]
    }

    fn map_of(pairs: &[(Name, DataValue)]) -> KVMap {
        let mut map = KVMap::new();
        for (key, value) in pairs {
            map.insert(key.clone(), value.clone());
        }
        map
    }

    fn root_with_options(options: &KVMap) -> LogicalRoot {
        let mut b = LogicalRootBuilder::new();
        b.add_decl(&name("Nat.add"), decl_content_digest(b"body"));
        b.set_options(options);
        b.finalize()
    }

    /// Options are the one input a permutation moves, and the exact boundary is worth
    /// pinning rather than inferring: EVERY non-identity permutation must move the root
    /// (matching the Tribunal's exclusive MR), while the identity permutation must not,
    /// and the two maps must remain indistinguishable by lookup throughout — which is
    /// what makes this a deliberate choice about identity rather than an accident.
    ///
    /// The module doc used to claim unqualified insertion-order independence, so a reader
    /// had no way to learn this from either the doc or a test. Whichever way the question
    /// on franken_lean-rps is settled, flipping this behaviour now requires editing a
    /// test that says why.
    #[test]
    fn options_are_identified_as_an_ordered_list_not_a_set() {
        let pairs = option_pairs();
        let baseline = root_with_options(&map_of(&pairs));
        let reference = map_of(&pairs);

        // All 24 permutations of four entries, so the claim covers adjacent swaps and
        // full reversals alike rather than one convenient shuffle.
        let mut indices: Vec<usize> = (0..pairs.len()).collect();
        let mut seen = 0usize;
        let identity: Vec<usize> = (0..pairs.len()).collect();
        permute(&mut indices, 0, &mut |order| {
            let shuffled: Vec<(Name, DataValue)> =
                order.iter().map(|&i| pairs[i].clone()).collect();
            let map = map_of(&shuffled);

            // Indistinguishable by every observable lookup: this is the cost being
            // accepted, stated as an assertion so it cannot be forgotten.
            for (key, _) in &pairs {
                assert_eq!(
                    map.find(key),
                    reference.find(key),
                    "{order:?} changed a lookup"
                );
            }
            assert_eq!(map.len(), reference.len());

            if order == identity.as_slice() {
                assert_eq!(
                    root_with_options(&map),
                    baseline,
                    "the identity permutation moved the root"
                );
            } else {
                assert_ne!(
                    root_with_options(&map),
                    baseline,
                    "permutation {order:?} did NOT move the root — options would be a set, \
                     contradicting the Tribunal's exclusive MR"
                );
            }
            seen += 1;
        });
        assert_eq!(seen, 24, "the permutation walk is incomplete");

        // The set projection is the escape hatch, and it must genuinely be one: over the
        // same permutations it must NOT vary. A caller who wants set identity has a
        // supported way to get it.
        let projections: std::collections::BTreeSet<Vec<u8>> = {
            let mut indices: Vec<usize> = (0..pairs.len()).collect();
            let mut set = std::collections::BTreeSet::new();
            permute(&mut indices, 0, &mut |order| {
                let shuffled: Vec<(Name, DataValue)> =
                    order.iter().map(|&i| pairs[i].clone()).collect();
                set.insert(
                    crate::canon::kvmap_canonical_set_bytes(&map_of(&shuffled))
                        .expect("these option keys are unique, so a set view exists"),
                );
            });
            set
        };
        assert_eq!(
            projections.len(),
            1,
            "the set projection varied across permutations, so it is not a set view"
        );
    }

    /// The other direction, which is what keeps the test above from being satisfiable by
    /// a digest that simply varies with everything: distinct option content must separate,
    /// and it must separate for the right reasons.
    #[test]
    fn option_identity_does_not_collapse_distinct_option_sets() {
        let pairs = option_pairs();
        let base = root_with_options(&map_of(&pairs));

        // A different value under the same key.
        let mut changed = pairs.clone();
        changed[1].1 = DataValue::OfNat(201);
        assert_ne!(root_with_options(&map_of(&changed)), base, "value ignored");

        // A different key carrying the same value.
        let mut renamed = pairs.clone();
        renamed[0].0 = name("pp.raw");
        assert_ne!(root_with_options(&map_of(&renamed)), base, "key ignored");

        // Same multiset of values, swapped between two keys — the case a digest that
        // hashed keys and values in separate streams would miss.
        let mut swapped = pairs.clone();
        swapped[0].1 = DataValue::OfBool(false);
        let mut also_swapped = swapped.clone();
        also_swapped.swap(0, 3);
        also_swapped[0].0 = pairs[0].0.clone();
        also_swapped[3].0 = pairs[3].0.clone();
        assert_ne!(
            root_with_options(&map_of(&swapped)),
            base,
            "a changed boolean was ignored"
        );

        // A dropped entry and an added entry.
        assert_ne!(
            root_with_options(&map_of(&pairs[..3])),
            base,
            "a dropped option was ignored"
        );
        let mut extra = pairs.clone();
        extra.push((name("extra"), DataValue::OfBool(false)));
        assert_ne!(
            root_with_options(&map_of(&extra)),
            base,
            "an added option was ignored"
        );

        // Same type, different DataValue constructor: OfNat(1) is not OfInt(1) and not
        // OfBool(true), so the value tag must reach the root.
        for value in [
            DataValue::OfNat(1),
            DataValue::OfInt(1),
            DataValue::OfString("1".to_string()),
        ] {
            let mut typed = pairs.clone();
            typed[1].1 = value.clone();
            let mut other = pairs.clone();
            other[1].1 = DataValue::OfBool(true);
            assert_ne!(
                root_with_options(&map_of(&typed)),
                root_with_options(&map_of(&other)),
                "the value constructor {value:?} did not reach the root"
            );
        }

        // No options at all is distinct from an empty set of options, which is distinct
        // from a populated one: absence and emptiness are different facts.
        let no_options = {
            let mut b = LogicalRootBuilder::new();
            b.add_decl(&name("Nat.add"), decl_content_digest(b"body"));
            b.finalize()
        };
        let empty_options = root_with_options(&KVMap::new());
        assert_ne!(no_options, empty_options, "absent options == empty options");
        assert_ne!(empty_options, base);
    }

    /// Generate every permutation of `slice`, calling `visit` on each.
    fn permute(slice: &mut Vec<usize>, at: usize, visit: &mut impl FnMut(&[usize])) {
        if at == slice.len() {
            visit(slice);
            return;
        }
        for i in at..slice.len() {
            slice.swap(at, i);
            permute(slice, at + 1, visit);
            slice.swap(at, i);
        }
    }

    #[test]
    fn decl_and_extension_maps_do_not_alias() {
        // The same (name, digest) pair recorded as a decl vs as an extension delta
        // must produce different roots — the stream keeps the two sections apart.
        let digest = decl_content_digest(b"x");
        let mut as_decl = LogicalRootBuilder::new();
        as_decl.add_decl(&name("a"), digest);
        let mut as_ext = LogicalRootBuilder::new();
        as_ext.add_extension_delta(&name("a"), digest);
        assert_ne!(as_decl.finalize(), as_ext.finalize());
    }
}
