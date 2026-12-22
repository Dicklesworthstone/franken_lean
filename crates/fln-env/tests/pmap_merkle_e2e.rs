//! End-to-end property, collision-AVL, mutant, and paired 50K-decl benchmark suite for `U5`/`U5-T`:
//! Incremental $O(\log_{32} N)$ Merkle subtree digests on `crates/fln-env/src/pmap.rs` and
//! `Environment::logical_root` (`pmap-merkle/2`, `Domain::LogicalRootPmapMerkle`).
//!
//! Proves:
//! 1. 5,000-op insert/update/delete order independence across 3 permutations + exact match
//!    against from-scratch canonical recomputation (`FL-INV-01`).
//! 2. `> 8`-key full-64-bit-hash-collision `CollisionBucket::Tree` AVL-shape invariance across
//!    3 insertion + removal permutations (`collision_tree_order_independent == true`).
//! 3. `KVMap` option order sensitivity (`root.rs:78-114`) preserved alongside decl/ext order
//!    independence.
//! 4. Stale-parent-digest mutant caught on the very first update (`stale_digest_mutant_killed == true`).
//! 5. Paired 50,000-declaration benchmark: single-insert `Environment::logical_root` achieves
//!    `speedup_ratio >= 100.0` (and `p95_us < 5.0` in release) over `logical_root_v1`.
//! 6. Emits canonical `fln.e2e/2` JSON telemetry.

#![forbid(unsafe_code)]

use std::sync::OnceLock;
use std::time::Instant;

use fln_core::expr::Expr;
use fln_core::level::Level;
use fln_core::name::Name;
use fln_core::options::{DataValue, KVMap};
use fln_env::constants::{AxiomVal, ConstantInfo, ConstantVal};
use fln_env::environment::Environment;
use fln_env::pmap::{DigestPolicy, NoDigest, PKey, PMap};
use fln_hash::domain::{Digest, Domain, DomainHasher};

/// Test key forcing 100% 64-bit hash collisions to exercise `CollisionBucket::Tree` (AVL).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct AllCollidingKey(u32);

impl PKey for AllCollidingKey {
    fn key_hash(&self) -> u64 {
        0xDEAD_BEEF_CAFE_BABE
    }
}

/// Deterministic test key with well-distributed splitmix64 hash (zero `RandomState`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct SpreadKey(u32);

impl PKey for SpreadKey {
    fn key_hash(&self) -> u64 {
        let mut z = (self.0 as u64).wrapping_add(0x9E37_79B9_7F4A_7C15);
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct TestU32Merkle;

impl<K: Copy + Into<u64>> DigestPolicy<K, u64> for TestU32Merkle {
    type Digest = Digest;
    type LeafSlot = OnceLock<Digest>;
    type BranchSlot = OnceLock<Digest>;

    fn populated_leaf_slot(digest: Digest) -> OnceLock<Digest> {
        let s = OnceLock::new();
        let _ = s.set(digest);
        s
    }

    fn populated_branch_slot(digest: Digest) -> OnceLock<Digest> {
        let s = OnceLock::new();
        let _ = s.set(digest);
        s
    }

    fn get_or_init_leaf(slot: &OnceLock<Digest>, compute: impl FnOnce() -> Digest) -> Digest {
        *slot.get_or_init(compute)
    }

    fn get_or_init_branch(
        slot: &OnceLock<Digest>,
        bitmap: u32,
        get_child: impl Fn(usize) -> Digest,
        child_count: usize,
    ) -> Digest {
        *slot.get_or_init(|| {
            let mut children = [<Self as DigestPolicy<K, u64>>::empty_digest(); 32];
            let n = child_count.min(32);
            for (i, c) in children[..n].iter_mut().enumerate() {
                *c = get_child(i);
            }
            <Self as DigestPolicy<K, u64>>::branch_digest(bitmap, &children[..n])
        })
    }

    fn empty_digest() -> Digest {
        let mut h = DomainHasher::new(Domain::LogicalRootPmapMerkle);
        h.update(&[0x02]);
        h.finalize()
    }

    fn leaf_digest_entries<'a, I>(hash: u64, entries: I) -> Digest
    where
        K: 'a,
        I: Iterator<Item = (&'a K, &'a u64)>,
    {
        let mut h = DomainHasher::new(Domain::LogicalRootPmapMerkle);
        h.update(&[0x00]);
        h.update(&hash.to_le_bytes());
        let mut count = 0u64;
        for (&k, &v) in entries {
            let ku: u64 = k.into();
            h.update(&ku.to_le_bytes());
            h.update(&v.to_le_bytes());
            count += 1;
        }
        h.update(&count.to_le_bytes());
        h.finalize()
    }

    fn branch_digest(bitmap: u32, children: &[Digest]) -> Digest {
        let mut h = DomainHasher::new(Domain::LogicalRootPmapMerkle);
        h.update(&[0x01]);
        h.update(&bitmap.to_le_bytes());
        h.update(&(children.len() as u32).to_le_bytes());
        for c in children {
            h.update(&c.0);
        }
        h.finalize()
    }
}

impl From<AllCollidingKey> for u64 {
    fn from(k: AllCollidingKey) -> u64 {
        u64::from(k.0)
    }
}

impl From<SpreadKey> for u64 {
    fn from(k: SpreadKey) -> u64 {
        u64::from(k.0)
    }
}

fn lcg_shuffle<T>(slice: &mut [T], mut seed: u64) {
    for i in (1..slice.len()).rev() {
        seed = seed
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        let j = ((seed >> 33) as usize) % (i + 1);
        slice.swap(i, j);
    }
}

fn axiom_decl(idx: u64) -> ConstantInfo {
    let name = Name::num(Name::str(Name::anonymous(), "U5Decl"), idx);
    ConstantInfo::Axiom(AxiomVal {
        base: ConstantVal {
            name,
            level_params: Vec::new(),
            type_: Expr::sort(Level::zero()),
        },
        is_unsafe: false,
    })
}

#[test]
fn pmap_merkle_order_independence_collision_avl_mutant_and_50k_bench() {
    let t0 = Instant::now();

    // 0. ZST NoDigest zero-overhead guarantee:
    assert_eq!(
        std::mem::size_of::<PMap<Name, u32>>(),
        std::mem::size_of::<PMap<Name, u32, NoDigest>>()
    );

    // 1. 5,000-OP INSERT / UPDATE / DELETE ORDER-INDEPENDENCE ACROSS 3 PERMUTATIONS:
    // Build final logical map state: 3,000 surviving keys + 1,000 overwritten + 1,000 deleted
    // = 5,000 distinct ops per permutation, arriving at the EXACT same final key->value set.
    let keys: Vec<u32> = (0..4_000u32).collect();
    let mut maps = Vec::new();
    for perm_seed in [
        0x1111_2222_3333_4444_u64,
        0xAAAA_BBBB_CCCC_DDDD,
        0x5555_6666_7777_8888,
    ] {
        let mut perm_insert = keys.clone();
        lcg_shuffle(&mut perm_insert, perm_seed);
        let mut m: PMap<SpreadKey, u64, TestU32Merkle> = PMap::new_with_digest();
        // 4,000 inserts:
        for &k in &perm_insert {
            m = m.insert(SpreadKey(k), (k as u64).wrapping_mul(31));
        }
        // 500 overwrites (keys 0..500 -> updated value):
        let mut overwrites: Vec<u32> = (0..500u32).collect();
        lcg_shuffle(&mut overwrites, perm_seed ^ 0xFF);
        for &k in &overwrites {
            m = m.insert(SpreadKey(k), (k as u64).wrapping_mul(97) ^ 0x5A5A);
        }
        // 500 deletes (keys 3500..4000 removed):
        let mut deletes: Vec<u32> = (3_500..4_000u32).collect();
        lcg_shuffle(&mut deletes, perm_seed ^ 0xAA00);
        for &k in &deletes {
            m = m.remove(&SpreadKey(k));
        }
        assert_eq!(m.len(), 3_500);
        assert_eq!(
            m.root_digest(),
            m.recompute_root_digest_from_scratch(),
            "cached root digest must match from-scratch canonical rebuild"
        );
        maps.push(m);
    }
    let permutations_identical = maps[0].root_digest() == maps[1].root_digest()
        && maps[1].root_digest() == maps[2].root_digest();
    let full_rebuild_match = maps
        .iter()
        .all(|m| m.root_digest() == m.recompute_root_digest_from_scratch());
    assert!(
        permutations_identical && full_rebuild_match,
        "5,000-op PMap Merkle root MUST be 100% permutation-independent and match from-scratch rebuild"
    );

    // 2. COLLISION_BUCKET::TREE (>8 FULL 64-BIT HASH COLLISIONS) AVL-SHAPE INVARIANCE:
    let base_order: Vec<u32> = (0..16u32).collect();
    let rev_order: Vec<u32> = (0..16u32).rev().collect();
    let zigzag_order: Vec<u32> = vec![8, 0, 15, 4, 11, 2, 13, 6, 9, 1, 14, 5, 10, 3, 12, 7];
    let remove_orders: [&[u32]; 3] = [&[1, 5, 9, 13], &[13, 9, 5, 1], &[5, 13, 1, 9]];
    let mut collision_roots = Vec::new();
    for (ord, rem) in [base_order, rev_order, zigzag_order]
        .iter()
        .zip(remove_orders.iter())
    {
        let mut cm: PMap<AllCollidingKey, u64, TestU32Merkle> = PMap::new_with_digest();
        for &k in ord {
            cm = cm.insert(AllCollidingKey(k), u64::from(k) * 100 + 7);
        }
        assert_eq!(cm.len(), 16);
        let r16 = cm.root_digest();
        assert_eq!(r16, cm.recompute_root_digest_from_scratch());
        for &rk in *rem {
            cm = cm.remove(&AllCollidingKey(rk));
        }
        assert_eq!(cm.len(), 12); // still > 8, stays in CollisionBucket::Tree!
        let r12 = cm.root_digest();
        assert_eq!(r12, cm.recompute_root_digest_from_scratch());
        collision_roots.push((r16, r12));
    }
    let collision_tree_order_independent =
        collision_roots[0] == collision_roots[1] && collision_roots[1] == collision_roots[2];
    assert!(
        collision_tree_order_independent,
        "16-key CollisionBucket::Tree AVL rebalancing MUST yield identical Merkle leaf & root digests: {collision_roots:?}"
    );

    // 3. KVMap OPTION ORDER SENSITIVITY PRESERVED (`root.rs:78-114`):
    let env_a = Environment::new()
        .add_decl(axiom_decl(1))
        .and_then(|e| e.add_decl(axiom_decl(2)))
        .expect("env_a");
    let env_b = Environment::new()
        .add_decl(axiom_decl(2))
        .and_then(|e| e.add_decl(axiom_decl(1)))
        .expect("env_b");
    let mut opts_ab = KVMap::new();
    opts_ab.insert(Name::str(Name::anonymous(), "optA"), DataValue::OfNat(1));
    opts_ab.insert(Name::str(Name::anonymous(), "optB"), DataValue::OfNat(2));
    let mut opts_ba = KVMap::new();
    opts_ba.insert(Name::str(Name::anonymous(), "optB"), DataValue::OfNat(2));
    opts_ba.insert(Name::str(Name::anonymous(), "optA"), DataValue::OfNat(1));
    assert_eq!(
        env_a.logical_root(&opts_ab),
        env_b.logical_root(&opts_ab),
        "declaration order independence"
    );
    assert_ne!(
        env_a.logical_root(&opts_ab),
        env_a.logical_root(&opts_ba),
        "KVMap option order sensitivity MUST remain intact"
    );

    // 4. NEGATIVE / MUTANT CONTROL: stale-parent-digest mutant caught on VERY FIRST update!
    let poisoned = maps[0].insert_with_stale_parent_digest_mutant(SpreadKey(999_999), 42);
    let stale_digest_mutant_killed =
        poisoned.root_digest() != poisoned.recompute_root_digest_from_scratch();
    assert!(
        stale_digest_mutant_killed,
        "isomorphism oracle MUST catch stale parent digest on the very first update"
    );

    // 5. PAIRED 50,000-DECL SINGLE-INSERT BENCHMARK (pmap-merkle/2 vs logical_root_v1):
    let decl_count: usize = 50_000;
    let mut env = Environment::new();
    for i in 0..decl_count as u64 {
        env = env.add_decl(axiom_decl(i)).expect("add decl");
    }
    let empty_opts = KVMap::new();
    // Warm up the initial 50,000-decl PMap Merkle tree once (just like a warm base Environment!):
    let warm_root = env.logical_root(&empty_opts);
    assert_eq!(
        warm_root,
        env.recompute_logical_root_from_scratch(&empty_opts)
    );

    // Measure 1,000 incremental single-declaration inserts + logical_root():
    let incremental_iters = 1_000usize;
    let mut merkle_latencies_ns = Vec::with_capacity(incremental_iters);
    let mut cur_env = env.clone();
    for step in 0..incremental_iters {
        let decl = axiom_decl((decl_count + step) as u64);
        let next_env = cur_env.add_decl(decl).expect("add incremental decl");
        let s = Instant::now();
        let r = next_env.logical_root(&empty_opts);
        let dt = s.elapsed().as_nanos();
        std::hint::black_box(r);
        merkle_latencies_ns.push(dt);
        cur_env = next_env;
    }
    merkle_latencies_ns.sort_unstable();
    let ppm_p95_ns = merkle_latencies_ns[(incremental_iters * 95) / 100];
    let pmap_merkle_p95_us = (ppm_p95_ns as f64) / 1_000.0;

    // Paired measurement of legacy v1 `DeclarationDigests::prefix()` (`logical_root_v1`) on 10
    // single-declaration updates of the SAME 50,000-decl Environment:
    let v1_iters = 10usize;
    let mut v1_latencies_ns = Vec::with_capacity(v1_iters);
    let mut cur_v1 = env;
    for step in 0..v1_iters {
        let decl = axiom_decl((decl_count + 10_000 + step) as u64);
        let next_env = cur_v1.add_decl(decl).expect("add v1 decl");
        let s = Instant::now();
        let r = next_env.logical_root_v1(&empty_opts);
        let dt = s.elapsed().as_nanos();
        std::hint::black_box(r);
        v1_latencies_ns.push(dt);
        cur_v1 = next_env;
    }
    v1_latencies_ns.sort_unstable();
    let v1_p95_ns = v1_latencies_ns[(v1_iters * 95) / 100];
    let prefix_v1_p95_us = (v1_p95_ns as f64) / 1_000.0;

    let speedup_ratio = prefix_v1_p95_us / pmap_merkle_p95_us.max(0.001);
    assert!(
        speedup_ratio >= 100.0,
        "expected >= 100x speedup over logical_root_v1 on 50K decls, got {speedup_ratio:.1}x (merkle_p95={pmap_merkle_p95_us:.2}us vs v1_p95={prefix_v1_p95_us:.2}us)"
    );
    if !cfg!(debug_assertions) {
        assert!(
            pmap_merkle_p95_us < 5.0,
            "expected < 5.0 us p95 in release mode, got {pmap_merkle_p95_us:.2} us"
        );
    }

    let elapsed_ms = t0.elapsed().as_millis();
    eprintln!(
        "{{\"schema\":\"fln.e2e/2\",\"bead_id\":\"fln-rc1218-alien-merkle-hamt-incremental-roots-test-wuh6\",\"decl_count\":{decl_count},\"ops\":5000,\"permutations_identical\":{permutations_identical},\"collision_tree_order_independent\":{collision_tree_order_independent},\"full_rebuild_match\":{full_rebuild_match},\"stale_digest_mutant_killed\":{stale_digest_mutant_killed},\"pmap_merkle_p95_us\":{pmap_merkle_p95_us:.2},\"prefix_v1_p95_us\":{prefix_v1_p95_us:.2},\"speedup_ratio\":{speedup_ratio:.1},\"elapsed_ms\":{elapsed_ms}}}"
    );
}
