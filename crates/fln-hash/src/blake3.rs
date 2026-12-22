//! BLAKE3 (spec: "BLAKE3: one function, fast everywhere", §2 "The BLAKE3
//! compression function" and §2.1 "Tree hashing and chunk processing").
//!
//! Owned, from-scratch, safe-Rust implementation of all three modes —
//! `hash`, `keyed_hash`, and `derive_key` — with incremental updating,
//! extendable output (XOF), and `#![forbid(unsafe_code)]` portable SIMD
//! compression (`std::simd::Simd<u32, 4>` on baseline targets and 8-chunk
//! AVX2 batches when compiled with `target_feature = "avx2"`). Verified
//! against the official upstream test vectors in `fixtures/blake3_vectors.txt`.

use std::simd::{Simd, simd_swizzle};

/// Bytes in the default hash output.
pub const OUT_LEN: usize = 32;
/// Bytes in a `keyed_hash` key.
pub const KEY_LEN: usize = 32;

const BLOCK_LEN: usize = 64;
const CHUNK_LEN: usize = 1024;

/// Domain flags (spec §2.3 "Flags"; d-word inputs to the compression function).
const CHUNK_START: u32 = 1 << 0;
const CHUNK_END: u32 = 1 << 1;
const PARENT: u32 = 1 << 2;
const ROOT: u32 = 1 << 3;
/// Reached only through `Hasher::new_keyed`; see the note there for why the mode is
/// retained even though the program's own hashing never selects it.
#[cfg_attr(not(test), allow(dead_code))]
const KEYED_HASH: u32 = 1 << 4;
const DERIVE_KEY_CONTEXT: u32 = 1 << 5;
const DERIVE_KEY_MATERIAL: u32 = 1 << 6;

/// Initialization vector (spec §2.2, table 1): the first eight SHA-256 IV words.
const IV: [u32; 8] = [
    0x6A09_E667,
    0xBB67_AE85,
    0x3C6E_F372,
    0xA54F_F53A,
    0x510E_527F,
    0x9B05_688C,
    0x1F83_D9AB,
    0x5BE0_CD19,
];

/// Precomputed message-word schedule across all 7 rounds (spec §2.2, table 2).
const MSG_SCHEDULE: [[usize; 16]; 7] = [
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
    [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8],
    [3, 4, 10, 12, 13, 2, 7, 14, 6, 5, 9, 0, 11, 15, 8, 1],
    [10, 7, 12, 9, 14, 3, 13, 15, 4, 0, 11, 2, 5, 8, 1, 6],
    [12, 13, 9, 11, 15, 10, 14, 8, 7, 2, 5, 3, 0, 1, 6, 4],
    [9, 14, 11, 5, 8, 12, 15, 1, 13, 3, 0, 10, 2, 6, 4, 7],
    [11, 15, 5, 0, 1, 9, 8, 6, 14, 10, 2, 12, 3, 4, 7, 13],
];

/// The quarter-round mixing function G (spec §2.2, fig. 2).
#[inline(always)]
const fn g(state: &mut [u32; 16], a: usize, b: usize, c: usize, d: usize, mx: u32, my: u32) {
    state[a] = state[a].wrapping_add(state[b]).wrapping_add(mx);
    state[d] = (state[d] ^ state[a]).rotate_right(16);
    state[c] = state[c].wrapping_add(state[d]);
    state[b] = (state[b] ^ state[c]).rotate_right(12);
    state[a] = state[a].wrapping_add(state[b]).wrapping_add(my);
    state[d] = (state[d] ^ state[a]).rotate_right(8);
    state[c] = state[c].wrapping_add(state[d]);
    state[b] = (state[b] ^ state[c]).rotate_right(7);
}

/// One full round: G over the four columns, then the four diagonals.
#[inline(always)]
const fn round(state: &mut [u32; 16], m: &[u32; 16], schedule: &[usize; 16]) {
    g(state, 0, 4, 8, 12, m[schedule[0]], m[schedule[1]]);
    g(state, 1, 5, 9, 13, m[schedule[2]], m[schedule[3]]);
    g(state, 2, 6, 10, 14, m[schedule[4]], m[schedule[5]]);
    g(state, 3, 7, 11, 15, m[schedule[6]], m[schedule[7]]);
    g(state, 0, 5, 10, 15, m[schedule[8]], m[schedule[9]]);
    g(state, 1, 6, 11, 12, m[schedule[10]], m[schedule[11]]);
    g(state, 2, 7, 8, 13, m[schedule[12]], m[schedule[13]]);
    g(state, 3, 4, 9, 14, m[schedule[14]], m[schedule[15]]);
}

/// The 7-round compression function (spec §2.2), returning the full 16-word
/// output state (the low 8 words are the chaining value; all 16 feed the XOF).
#[inline]
const fn compress(
    chaining_value: &[u32; 8],
    block_words: &[u32; 16],
    counter: u64,
    block_len: u32,
    flags: u32,
) -> [u32; 16] {
    let mut state = [
        chaining_value[0],
        chaining_value[1],
        chaining_value[2],
        chaining_value[3],
        chaining_value[4],
        chaining_value[5],
        chaining_value[6],
        chaining_value[7],
        IV[0],
        IV[1],
        IV[2],
        IV[3],
        counter as u32,
        (counter >> 32) as u32,
        block_len,
        flags,
    ];

    round(&mut state, block_words, &MSG_SCHEDULE[0]);
    round(&mut state, block_words, &MSG_SCHEDULE[1]);
    round(&mut state, block_words, &MSG_SCHEDULE[2]);
    round(&mut state, block_words, &MSG_SCHEDULE[3]);
    round(&mut state, block_words, &MSG_SCHEDULE[4]);
    round(&mut state, block_words, &MSG_SCHEDULE[5]);
    round(&mut state, block_words, &MSG_SCHEDULE[6]);

    let mut i = 0;
    while i < 8 {
        state[i] ^= state[i + 8];
        state[i + 8] ^= chaining_value[i];
        i += 1;
    }
    state
}

/// Compile-time derivation of the 8 key words for a short (<= 64 B) `derive_key`
/// context string (spec §2.6).
pub(crate) const fn derive_key_words_short(context: &str) -> [u32; 8] {
    let bytes = context.as_bytes();
    assert!(
        bytes.len() <= BLOCK_LEN,
        "derive_key context exceeds one block"
    );
    let mut block = [0u8; BLOCK_LEN];
    let mut i = 0;
    while i < bytes.len() {
        block[i] = bytes[i];
        i += 1;
    }
    let mut words = [0u32; 16];
    let mut w = 0;
    while w < 16 {
        let b = w * 4;
        words[w] = u32::from_le_bytes([block[b], block[b + 1], block[b + 2], block[b + 3]]);
        w += 1;
    }
    let out = compress(
        &IV,
        &words,
        0,
        bytes.len() as u32,
        DERIVE_KEY_CONTEXT | CHUNK_START | CHUNK_END | ROOT,
    );
    [
        out[0], out[1], out[2], out[3], out[4], out[5], out[6], out[7],
    ]
}

fn first_8_words(compression_output: [u32; 16]) -> [u32; 8] {
    let mut cv = [0u32; 8];
    cv.copy_from_slice(&compression_output[..8]);
    cv
}

/// Interpret a 64-byte block as 16 little-endian message words (spec §2.2).
#[inline(always)]
fn words_from_le_block(block: &[u8; BLOCK_LEN]) -> [u32; 16] {
    let mut words = [0u32; 16];
    for (word, chunk) in words.iter_mut().zip(block.as_chunks::<4>().0) {
        *word = u32::from_le_bytes(*chunk);
    }
    words
}

#[inline(always)]
fn simd_rotr<const N: usize, const R: u32>(x: Simd<u32, N>) -> Simd<u32, N> {
    (x >> Simd::splat(R)) | (x << Simd::splat(32 - R))
}

#[inline(always)]
fn round_row_simd(
    r0: &mut Simd<u32, 4>,
    r1: &mut Simd<u32, 4>,
    r2: &mut Simd<u32, 4>,
    r3: &mut Simd<u32, 4>,
    m: &[u32; 16],
    s: &[usize; 16],
) {
    let mx0 = Simd::from_array([m[s[0]], m[s[2]], m[s[4]], m[s[6]]]);
    let my0 = Simd::from_array([m[s[1]], m[s[3]], m[s[5]], m[s[7]]]);
    *r0 += *r1 + mx0;
    *r3 = simd_rotr::<4, 16>(*r3 ^ *r0);
    *r2 += *r3;
    *r1 = simd_rotr::<4, 12>(*r1 ^ *r2);
    *r0 += *r1 + my0;
    *r3 = simd_rotr::<4, 8>(*r3 ^ *r0);
    *r2 += *r3;
    *r1 = simd_rotr::<4, 7>(*r1 ^ *r2);

    *r1 = simd_swizzle!(*r1, [1, 2, 3, 0]);
    *r2 = simd_swizzle!(*r2, [2, 3, 0, 1]);
    *r3 = simd_swizzle!(*r3, [3, 0, 1, 2]);

    let mx1 = Simd::from_array([m[s[8]], m[s[10]], m[s[12]], m[s[14]]]);
    let my1 = Simd::from_array([m[s[9]], m[s[11]], m[s[13]], m[s[15]]]);
    *r0 += *r1 + mx1;
    *r3 = simd_rotr::<4, 16>(*r3 ^ *r0);
    *r2 += *r3;
    *r1 = simd_rotr::<4, 12>(*r1 ^ *r2);
    *r0 += *r1 + my1;
    *r3 = simd_rotr::<4, 8>(*r3 ^ *r0);
    *r2 += *r3;
    *r1 = simd_rotr::<4, 7>(*r1 ^ *r2);

    *r1 = simd_swizzle!(*r1, [3, 0, 1, 2]);
    *r2 = simd_swizzle!(*r2, [2, 3, 0, 1]);
    *r3 = simd_swizzle!(*r3, [1, 2, 3, 0]);
}

/// Safe-Rust 4-lane row-vectorized single-block compression (speeds up small
/// inputs, parent nodes, and XOF output blocks on SSE2/AVX2/NEON/WASM128).
#[inline]
fn compress_simd(
    chaining_value: &[u32; 8],
    block_words: &[u32; 16],
    counter: u64,
    block_len: u32,
    flags: u32,
) -> [u32; 16] {
    let cv0 = Simd::from_array([
        chaining_value[0],
        chaining_value[1],
        chaining_value[2],
        chaining_value[3],
    ]);
    let cv1 = Simd::from_array([
        chaining_value[4],
        chaining_value[5],
        chaining_value[6],
        chaining_value[7],
    ]);
    let mut r0 = cv0;
    let mut r1 = cv1;
    let mut r2 = Simd::from_array([IV[0], IV[1], IV[2], IV[3]]);
    let mut r3 = Simd::from_array([counter as u32, (counter >> 32) as u32, block_len, flags]);

    for schedule in &MSG_SCHEDULE {
        round_row_simd(&mut r0, &mut r1, &mut r2, &mut r3, block_words, schedule);
    }

    let out0 = (r0 ^ r2).to_array();
    let out1 = (r1 ^ r3).to_array();
    let out2 = (r2 ^ cv0).to_array();
    let out3 = (r3 ^ cv1).to_array();
    [
        out0[0], out0[1], out0[2], out0[3], out1[0], out1[1], out1[2], out1[3], out2[0], out2[1],
        out2[2], out2[3], out3[0], out3[1], out3[2], out3[3],
    ]
}

/// Vectorized quarter-round G across `N` independent chunks in SoA layout.
#[inline(always)]
fn g_lanes<const N: usize>(
    state: &mut [Simd<u32, N>; 16],
    a: usize,
    b: usize,
    c: usize,
    d: usize,
    mx: Simd<u32, N>,
    my: Simd<u32, N>,
) {
    state[a] += state[b] + mx;
    state[d] = simd_rotr::<N, 16>(state[d] ^ state[a]);
    state[c] += state[d];
    state[b] = simd_rotr::<N, 12>(state[b] ^ state[c]);
    state[a] += state[b] + my;
    state[d] = simd_rotr::<N, 8>(state[d] ^ state[a]);
    state[c] += state[d];
    state[b] = simd_rotr::<N, 7>(state[b] ^ state[c]);
}

#[inline(always)]
fn round_lanes<const N: usize>(
    state: &mut [Simd<u32, N>; 16],
    m: &[Simd<u32, N>; 16],
    schedule: &[usize; 16],
) {
    g_lanes(state, 0, 4, 8, 12, m[schedule[0]], m[schedule[1]]);
    g_lanes(state, 1, 5, 9, 13, m[schedule[2]], m[schedule[3]]);
    g_lanes(state, 2, 6, 10, 14, m[schedule[4]], m[schedule[5]]);
    g_lanes(state, 3, 7, 11, 15, m[schedule[6]], m[schedule[7]]);
    g_lanes(state, 0, 5, 10, 15, m[schedule[8]], m[schedule[9]]);
    g_lanes(state, 1, 6, 11, 12, m[schedule[10]], m[schedule[11]]);
    g_lanes(state, 2, 7, 8, 13, m[schedule[12]], m[schedule[13]]);
    g_lanes(state, 3, 4, 9, 14, m[schedule[14]], m[schedule[15]]);
}

/// Compress `N` contiguous full 1024-byte non-root chunks in parallel using
/// `#![forbid(unsafe_code)]` portable SIMD (`Simd<u32, 4>` on SSE2/NEON/WASM128
/// and `Simd<u32, 8>` on AVX2). Each lane `i` receives chunk counter
/// `base_counter + i`.
#[inline]
fn compress_chunks<const N: usize>(
    chunks: &[u8],
    key_words: &[u32; 8],
    base_counter: u64,
    flags: u32,
) -> [[u32; 8]; N] {
    // Both streaming and parallel callers pass exactly one batch. Keep the
    // length visible in release builds so the byte gathers below need only
    // this one bounds check even when the compiler cannot inline the caller.
    assert_eq!(chunks.len(), N * CHUNK_LEN);
    let mut cv: [Simd<u32, N>; 8] = std::array::from_fn(|w| Simd::splat(key_words[w]));
    let counter_lo: Simd<u32, N> =
        Simd::from_array(std::array::from_fn(|i| (base_counter + i as u64) as u32));
    let counter_hi: Simd<u32, N> = Simd::from_array(std::array::from_fn(|i| {
        ((base_counter + i as u64) >> 32) as u32
    }));
    let block_len_vec: Simd<u32, N> = Simd::splat(BLOCK_LEN as u32);
    let iv0: Simd<u32, N> = Simd::splat(IV[0]);
    let iv1: Simd<u32, N> = Simd::splat(IV[1]);
    let iv2: Simd<u32, N> = Simd::splat(IV[2]);
    let iv3: Simd<u32, N> = Simd::splat(IV[3]);

    for block_idx in 0..16 {
        let block_offset = block_idx * BLOCK_LEN;
        let m: [Simd<u32, N>; 16] = std::array::from_fn(|w| {
            let word_offset = block_offset + w * 4;
            Simd::from_array(std::array::from_fn(|lane| {
                let start = lane * CHUNK_LEN + word_offset;
                u32::from_le_bytes([
                    chunks[start],
                    chunks[start + 1],
                    chunks[start + 2],
                    chunks[start + 3],
                ])
            }))
        });
        let block_flags: Simd<u32, N> = Simd::splat(
            flags
                | if block_idx == 0 {
                    CHUNK_START
                } else if block_idx == 15 {
                    CHUNK_END
                } else {
                    0
                },
        );
        let mut state: [Simd<u32, N>; 16] = [
            cv[0],
            cv[1],
            cv[2],
            cv[3],
            cv[4],
            cv[5],
            cv[6],
            cv[7],
            iv0,
            iv1,
            iv2,
            iv3,
            counter_lo,
            counter_hi,
            block_len_vec,
            block_flags,
        ];
        round_lanes(&mut state, &m, &MSG_SCHEDULE[0]);
        round_lanes(&mut state, &m, &MSG_SCHEDULE[1]);
        round_lanes(&mut state, &m, &MSG_SCHEDULE[2]);
        round_lanes(&mut state, &m, &MSG_SCHEDULE[3]);
        round_lanes(&mut state, &m, &MSG_SCHEDULE[4]);
        round_lanes(&mut state, &m, &MSG_SCHEDULE[5]);
        round_lanes(&mut state, &m, &MSG_SCHEDULE[6]);
        for w in 0..8 {
            cv[w] = state[w] ^ state[w + 8];
        }
    }

    std::array::from_fn(|lane| std::array::from_fn(|w| cv[w][lane]))
}

/// Compress one full 1024-byte non-root chunk directly without buffering through
/// `ChunkState::block`.
#[inline]
fn compress_single_chunk(
    chunk: &[u8; CHUNK_LEN],
    key_words: &[u32; 8],
    chunk_counter: u64,
    flags: u32,
) -> [u32; 8] {
    let mut cv = *key_words;
    let blocks = chunk.as_chunks::<BLOCK_LEN>().0;
    for (block_idx, block) in blocks.iter().enumerate() {
        let block_words = words_from_le_block(block);
        let block_flags = flags
            | if block_idx == 0 {
                CHUNK_START
            } else if block_idx == 15 {
                CHUNK_END
            } else {
                0
            };
        cv = first_8_words(compress_simd(
            &cv,
            &block_words,
            chunk_counter,
            BLOCK_LEN as u32,
            block_flags,
        ));
    }
    cv
}

/// Interpret a 32-byte key as 8 little-endian key words (spec §2.3).
fn words_from_le_key(key: &[u8; KEY_LEN]) -> [u32; 8] {
    let mut words = [0u32; 8];
    for (word, chunk) in words.iter_mut().zip(key.as_chunks::<4>().0) {
        *word = u32::from_le_bytes(*chunk);
    }
    words
}

/// A pending compression whose ROOT-flagged evaluation drives the XOF
/// (spec §2.6 "Extendable output"): the root's final block is recompressed
/// with an incrementing output block counter to produce arbitrary output.
#[derive(Clone, Copy)]
struct Output {
    input_chaining_value: [u32; 8],
    block_words: [u32; 16],
    counter: u64,
    block_len: u32,
    flags: u32,
}

impl Output {
    fn chaining_value(&self) -> [u32; 8] {
        first_8_words(compress_simd(
            &self.input_chaining_value,
            &self.block_words,
            self.counter,
            self.block_len,
            self.flags,
        ))
    }

    fn root_output_bytes(&self, out: &mut [u8]) {
        for (output_block_counter, out_block) in out.chunks_mut(2 * OUT_LEN).enumerate() {
            let words = compress_simd(
                &self.input_chaining_value,
                &self.block_words,
                output_block_counter as u64,
                self.block_len,
                self.flags | ROOT,
            );
            for (word, out_word) in words.iter().zip(out_block.chunks_mut(4)) {
                out_word.copy_from_slice(&word.to_le_bytes()[..out_word.len()]);
            }
        }
    }
}

/// Incremental state for one 1024-byte chunk (spec §2.1): sixteen 64-byte
/// blocks chained with CHUNK_START on the first and CHUNK_END on the last.
#[derive(Clone, Copy, Debug)]
struct ChunkState {
    chaining_value: [u32; 8],
    chunk_counter: u64,
    block: [u8; BLOCK_LEN],
    block_len: u8,
    blocks_compressed: u8,
    flags: u32,
}

impl ChunkState {
    fn new(key_words: &[u32; 8], chunk_counter: u64, flags: u32) -> ChunkState {
        ChunkState {
            chaining_value: *key_words,
            chunk_counter,
            block: [0; BLOCK_LEN],
            block_len: 0,
            blocks_compressed: 0,
            flags,
        }
    }

    fn len(&self) -> usize {
        BLOCK_LEN * self.blocks_compressed as usize + self.block_len as usize
    }

    fn start_flag(&self) -> u32 {
        if self.blocks_compressed == 0 {
            CHUNK_START
        } else {
            0
        }
    }

    fn update(&mut self, mut input: &[u8]) {
        while !input.is_empty() {
            // A full buffered block is compressed only once more input
            // arrives, so the final block always stays buffered for
            // CHUNK_END / ROOT finalization.
            if self.block_len as usize == BLOCK_LEN {
                let block_words = words_from_le_block(&self.block);
                self.chaining_value = first_8_words(compress_simd(
                    &self.chaining_value,
                    &block_words,
                    self.chunk_counter,
                    BLOCK_LEN as u32,
                    self.flags | self.start_flag(),
                ));
                self.blocks_compressed += 1;
                self.block_len = 0;
            }
            // Fast path: compress full 64-byte blocks directly from `input`
            // without copying into `self.block`, leaving at least 1 byte for
            // the final buffered block.
            if self.block_len == 0 && input.len() > BLOCK_LEN {
                while input.len() > BLOCK_LEN {
                    let (head, tail) = input.split_at(BLOCK_LEN);
                    let block: &[u8; BLOCK_LEN] = head.try_into().expect("64-byte block");
                    let block_words = words_from_le_block(block);
                    self.chaining_value = first_8_words(compress_simd(
                        &self.chaining_value,
                        &block_words,
                        self.chunk_counter,
                        BLOCK_LEN as u32,
                        self.flags | self.start_flag(),
                    ));
                    self.blocks_compressed += 1;
                    input = tail;
                }
            }
            let want = BLOCK_LEN - self.block_len as usize;
            let take = want.min(input.len());
            self.block[self.block_len as usize..self.block_len as usize + take]
                .copy_from_slice(&input[..take]);
            self.block_len += take as u8;
            input = &input[take..];
        }
    }

    fn output(&self) -> Output {
        let mut block = [0u8; BLOCK_LEN];
        let len = self.block_len as usize;
        block[..len].copy_from_slice(&self.block[..len]);
        Output {
            input_chaining_value: self.chaining_value,
            block_words: words_from_le_block(&block),
            counter: self.chunk_counter,
            block_len: u32::from(self.block_len),
            flags: self.flags | self.start_flag() | CHUNK_END,
        }
    }
}

/// One parent-node compression (spec §2.1): two child chaining values form a
/// 64-byte block, counter 0, PARENT flag.
fn parent_output(
    left_child_cv: [u32; 8],
    right_child_cv: [u32; 8],
    key_words: &[u32; 8],
    flags: u32,
) -> Output {
    let mut block_words = [0u32; 16];
    block_words[..8].copy_from_slice(&left_child_cv);
    block_words[8..].copy_from_slice(&right_child_cv);
    Output {
        input_chaining_value: *key_words,
        block_words,
        counter: 0,
        block_len: BLOCK_LEN as u32,
        flags: PARENT | flags,
    }
}

fn parent_cv(
    left_child_cv: [u32; 8],
    right_child_cv: [u32; 8],
    key_words: &[u32; 8],
    flags: u32,
) -> [u32; 8] {
    parent_output(left_child_cv, right_child_cv, key_words, flags).chaining_value()
}

/// 2^54 chunk chaining values cover the full 2^64-byte input range
/// (spec §5.1.2 gives 54 as the maximum tree height at 1 KiB chunks).
const MAX_STACK_DEPTH: usize = 54;

/// An incremental BLAKE3 hasher for all three modes (spec §2.3–§2.6).
///
/// Maintains the current chunk state plus a stack of subtree chaining values;
/// the left-full merging rule (spec §2.1) merges a completed subtree exactly
/// when the total chunk count gains a trailing zero bit.
#[derive(Clone, Debug)]
pub struct Hasher {
    chunk_state: ChunkState,
    key_words: [u32; 8],
    cv_stack: Vec<[u32; 8]>,
    flags: u32,
}

impl Hasher {
    #[inline]
    fn new_internal(key_words: [u32; 8], flags: u32) -> Hasher {
        Hasher {
            chunk_state: ChunkState::new(&key_words, 0, flags),
            key_words,
            cv_stack: Vec::new(),
            flags,
        }
    }

    #[inline]
    pub(crate) fn new_with_derived_key(key_words: [u32; 8]) -> Hasher {
        Hasher::new_internal(key_words, DERIVE_KEY_MATERIAL)
    }

    /// Zero-allocation one-shot derived-key hash optimized for short (`<= 1 KiB`)
    /// inputs such as Merkle expression-node records.
    #[inline]
    pub(crate) fn hash_one_shot_derived(key_words: &[u32; 8], input: &[u8]) -> [u8; OUT_LEN] {
        if input.len() > CHUNK_LEN {
            let mut hasher = Hasher::new_with_derived_key(*key_words);
            hasher.update(input);
            return hasher.finalize();
        }
        let mut cv = *key_words;
        let mut flags = DERIVE_KEY_MATERIAL | CHUNK_START;
        let mut rest = input;
        while rest.len() > BLOCK_LEN {
            let (block, tail) = rest.split_at(BLOCK_LEN);
            let words = words_from_le_block(block.try_into().expect("64 bytes"));
            let out = compress_simd(&cv, &words, 0, BLOCK_LEN as u32, flags);
            cv.copy_from_slice(&out[..8]);
            flags = DERIVE_KEY_MATERIAL;
            rest = tail;
        }
        let mut last_block = [0u8; BLOCK_LEN];
        last_block[..rest.len()].copy_from_slice(rest);
        let words = words_from_le_block(&last_block);
        let out = compress_simd(&cv, &words, 0, rest.len() as u32, flags | CHUNK_END | ROOT);
        let mut digest = [0u8; OUT_LEN];
        for (dst, &word) in digest.as_chunks_mut::<4>().0.iter_mut().zip(&out[..8]) {
            *dst = word.to_le_bytes();
        }
        digest
    }

    #[inline(always)]
    fn app_block1_words(tag: u8, fd: &[u8; 32], ad: &[u8; 32]) -> [u32; 16] {
        [
            u32::from_le_bytes([tag, fd[0], fd[1], fd[2]]),
            u32::from_le_bytes([fd[3], fd[4], fd[5], fd[6]]),
            u32::from_le_bytes([fd[7], fd[8], fd[9], fd[10]]),
            u32::from_le_bytes([fd[11], fd[12], fd[13], fd[14]]),
            u32::from_le_bytes([fd[15], fd[16], fd[17], fd[18]]),
            u32::from_le_bytes([fd[19], fd[20], fd[21], fd[22]]),
            u32::from_le_bytes([fd[23], fd[24], fd[25], fd[26]]),
            u32::from_le_bytes([fd[27], fd[28], fd[29], fd[30]]),
            u32::from_le_bytes([fd[31], ad[0], ad[1], ad[2]]),
            u32::from_le_bytes([ad[3], ad[4], ad[5], ad[6]]),
            u32::from_le_bytes([ad[7], ad[8], ad[9], ad[10]]),
            u32::from_le_bytes([ad[11], ad[12], ad[13], ad[14]]),
            u32::from_le_bytes([ad[15], ad[16], ad[17], ad[18]]),
            u32::from_le_bytes([ad[19], ad[20], ad[21], ad[22]]),
            u32::from_le_bytes([ad[23], ad[24], ad[25], ad[26]]),
            u32::from_le_bytes([ad[27], ad[28], ad[29], ad[30]]),
        ]
    }

    /// Specialized two-block derived-key hash for a 65-byte `[tag, fd(32), ad(32)]`
    /// Merkle `App` record, avoiding stack buffer copies and loops.
    #[inline]
    pub(crate) fn hash_app_derived(
        key_words: &[u32; 8],
        tag: u8,
        fd: &[u8; 32],
        ad: &[u8; 32],
    ) -> [u8; OUT_LEN] {
        let w1 = Self::app_block1_words(tag, fd, ad);
        let out1 = compress_simd(
            key_words,
            &w1,
            0,
            BLOCK_LEN as u32,
            DERIVE_KEY_MATERIAL | CHUNK_START,
        );
        let cv = first_8_words(out1);
        let mut w2 = [0u32; 16];
        w2[0] = u32::from(ad[31]);
        let out2 = compress_simd(&cv, &w2, 0, 1, DERIVE_KEY_MATERIAL | CHUNK_END | ROOT);
        let mut digest = [0u8; OUT_LEN];
        for (dst, &word) in digest.as_chunks_mut::<4>().0.iter_mut().zip(&out2[..8]) {
            *dst = word.to_le_bytes();
        }
        digest
    }

    /// Parallel `N`-lane portable-SIMD derived-key hash of `N` independent 65-byte
    /// `[tag, fd(32), ad(32)]` Merkle `App` records (4-lane SSE/NEON, 8-lane AVX2).
    #[inline]
    pub(crate) fn hash_batch_n_app_derived<const N: usize>(
        key_words: &[u32; 8],
        tag: u8,
        pairs: &[([u8; 32], [u8; 32]); N],
    ) -> [[u8; OUT_LEN]; N] {
        let lane_words: [[u32; 16]; N] =
            std::array::from_fn(|i| Self::app_block1_words(tag, &pairs[i].0, &pairs[i].1));
        let m1: [Simd<u32, N>; 16] =
            std::array::from_fn(|w| Simd::from_array(std::array::from_fn(|i| lane_words[i][w])));
        let zero: Simd<u32, N> = Simd::splat(0);
        let iv0: Simd<u32, N> = Simd::splat(IV[0]);
        let iv1: Simd<u32, N> = Simd::splat(IV[1]);
        let iv2: Simd<u32, N> = Simd::splat(IV[2]);
        let iv3: Simd<u32, N> = Simd::splat(IV[3]);

        let mut state: [Simd<u32, N>; 16] = [
            Simd::splat(key_words[0]),
            Simd::splat(key_words[1]),
            Simd::splat(key_words[2]),
            Simd::splat(key_words[3]),
            Simd::splat(key_words[4]),
            Simd::splat(key_words[5]),
            Simd::splat(key_words[6]),
            Simd::splat(key_words[7]),
            iv0,
            iv1,
            iv2,
            iv3,
            zero,
            zero,
            Simd::splat(BLOCK_LEN as u32),
            Simd::splat(DERIVE_KEY_MATERIAL | CHUNK_START),
        ];
        for schedule in &MSG_SCHEDULE {
            round_lanes(&mut state, &m1, schedule);
        }

        let mut state2: [Simd<u32, N>; 16] = [
            state[0] ^ state[8],
            state[1] ^ state[9],
            state[2] ^ state[10],
            state[3] ^ state[11],
            state[4] ^ state[12],
            state[5] ^ state[13],
            state[6] ^ state[14],
            state[7] ^ state[15],
            iv0,
            iv1,
            iv2,
            iv3,
            zero,
            zero,
            Simd::splat(1),
            Simd::splat(DERIVE_KEY_MATERIAL | CHUNK_END | ROOT),
        ];
        let mut m2: [Simd<u32, N>; 16] = [zero; 16];
        m2[0] = Simd::from_array(std::array::from_fn(|i| u32::from(pairs[i].1[31])));
        for schedule in &MSG_SCHEDULE {
            round_lanes(&mut state2, &m2, schedule);
        }

        let words_out: [[u32; N]; 8] =
            std::array::from_fn(|w| (state2[w] ^ state2[w + 8]).to_array());
        std::array::from_fn(|lane| {
            let mut digest = [0u8; OUT_LEN];
            for (w, dst) in digest.as_chunks_mut::<4>().0.iter_mut().enumerate() {
                *dst = words_out[w][lane].to_le_bytes();
            }
            digest
        })
    }

    /// Parallel `N`-lane portable-SIMD derived-key hash of `N` independent single-block
    /// (`<= 64`-byte, zero-padded) records.
    #[inline]
    pub(crate) fn hash_batch_n_single_block_derived<const N: usize>(
        key_words: &[u32; 8],
        blocks: &[[u8; BLOCK_LEN]; N],
        lens: &[u32; N],
    ) -> [[u8; OUT_LEN]; N] {
        let lane_words: [[u32; 16]; N] = std::array::from_fn(|i| words_from_le_block(&blocks[i]));
        let m: [Simd<u32, N>; 16] =
            std::array::from_fn(|w| Simd::from_array(std::array::from_fn(|i| lane_words[i][w])));
        let zero: Simd<u32, N> = Simd::splat(0);
        let mut state: [Simd<u32, N>; 16] = [
            Simd::splat(key_words[0]),
            Simd::splat(key_words[1]),
            Simd::splat(key_words[2]),
            Simd::splat(key_words[3]),
            Simd::splat(key_words[4]),
            Simd::splat(key_words[5]),
            Simd::splat(key_words[6]),
            Simd::splat(key_words[7]),
            Simd::splat(IV[0]),
            Simd::splat(IV[1]),
            Simd::splat(IV[2]),
            Simd::splat(IV[3]),
            zero,
            zero,
            Simd::from_array(*lens),
            Simd::splat(DERIVE_KEY_MATERIAL | CHUNK_START | CHUNK_END | ROOT),
        ];
        for schedule in &MSG_SCHEDULE {
            round_lanes(&mut state, &m, schedule);
        }
        let words_out: [[u32; N]; 8] =
            std::array::from_fn(|w| (state[w] ^ state[w + 8]).to_array());
        std::array::from_fn(|lane| {
            let mut digest = [0u8; OUT_LEN];
            for (w, dst) in digest.as_chunks_mut::<4>().0.iter_mut().enumerate() {
                *dst = words_out[w][lane].to_le_bytes();
            }
            digest
        })
    }

    /// Regular hash mode: key words are the IV, no mode flag (spec §2.4).
    pub fn new() -> Hasher {
        Hasher::new_internal(IV, 0)
    }

    /// Keyed hash mode: the 32-byte key supplies the key words, KEYED_HASH
    /// flag on every compression (spec §2.5).
    ///
    /// The registry never selects this mode — domain separation goes through
    /// `derive_key` — so nothing outside `mod tests` calls it. It is retained
    /// deliberately: the official vector suite checks all three modes on every row,
    /// and `ci/PARITY_LEDGER.txt` carries an L2 `BLAKE3.keyed_hash` row that those
    /// vectors are the evidence for. Dropping it would retire a ledger row, which is
    /// not a refactor. The allow is scoped to non-test builds so that if the vector
    /// suite ever stops exercising it, the warning comes back.
    #[cfg_attr(not(test), allow(dead_code))]
    pub fn new_keyed(key: &[u8; KEY_LEN]) -> Hasher {
        Hasher::new_internal(words_from_le_key(key), KEYED_HASH)
    }

    /// Key derivation mode (spec §2.6): hash the context string under
    /// DERIVE_KEY_CONTEXT with the IV key, then use its 32-byte output as the
    /// key words under DERIVE_KEY_MATERIAL.
    #[cfg_attr(not(test), allow(dead_code))]
    pub fn new_derive_key(context: &str) -> Hasher {
        let mut context_hasher = Hasher::new_internal(IV, DERIVE_KEY_CONTEXT);
        context_hasher.update(context.as_bytes());
        let context_key = context_hasher.finalize();
        Hasher::new_internal(words_from_le_key(&context_key), DERIVE_KEY_MATERIAL)
    }

    fn push_stack(&mut self, cv: [u32; 8]) {
        debug_assert!(self.cv_stack.len() < MAX_STACK_DEPTH);
        self.cv_stack.push(cv);
    }

    fn pop_stack(&mut self) -> [u32; 8] {
        self.cv_stack.pop().expect("cv_stack non-empty")
    }

    /// Left-full subtree merging (spec §2.1): after completing chunk number
    /// `total_chunks - 1`, merge once per trailing one bit that turned into a
    /// carry — i.e. pop and merge while `total_chunks` is even after shifts.
    fn add_chunk_chaining_value(&mut self, mut new_cv: [u32; 8], mut total_chunks: u64) {
        while total_chunks & 1 == 0 {
            new_cv = parent_cv(self.pop_stack(), new_cv, &self.key_words, self.flags);
            total_chunks >>= 1;
        }
        self.push_stack(new_cv);
    }

    /// Absorb `input`; splitting input across calls at any byte boundaries
    /// yields the same digest as a single call.
    pub fn update(&mut self, mut input: &[u8]) -> &mut Hasher {
        if input.is_empty() {
            return self;
        }
        // Finish any partially filled (or previously completed) current chunk
        // first, preserving the rule that a completed chunk is folded into the
        // tree only when strictly more input remains.
        if self.chunk_state.len() > 0 {
            if self.chunk_state.len() == CHUNK_LEN {
                let chunk_cv = self.chunk_state.output().chaining_value();
                let total_chunks = self.chunk_state.chunk_counter + 1;
                self.add_chunk_chaining_value(chunk_cv, total_chunks);
                self.chunk_state = ChunkState::new(&self.key_words, total_chunks, self.flags);
            } else {
                let want = CHUNK_LEN - self.chunk_state.len();
                let take = want.min(input.len());
                self.chunk_state.update(&input[..take]);
                input = &input[take..];
                if input.is_empty() {
                    return self;
                }
                let chunk_cv = self.chunk_state.output().chaining_value();
                let total_chunks = self.chunk_state.chunk_counter + 1;
                self.add_chunk_chaining_value(chunk_cv, total_chunks);
                self.chunk_state = ChunkState::new(&self.key_words, total_chunks, self.flags);
            }
        }

        // `self.chunk_state` is now empty and `input` is non-empty. Compress
        // complete non-final chunks in 8-way (AVX2), 4-way (SSE2/NEON/WASM128),
        // and 1-way batches, strictly leaving at least 1 trailing byte for
        // `self.chunk_state` so ROOT finalization stays exact.
        #[cfg(target_feature = "avx2")]
        while input.len() > 8 * CHUNK_LEN {
            let (batch, rest) = input.split_at(8 * CHUNK_LEN);
            let base_counter = self.chunk_state.chunk_counter;
            let cvs = compress_chunks::<8>(batch, &self.key_words, base_counter, self.flags);
            for (lane, cv) in cvs.into_iter().enumerate() {
                self.add_chunk_chaining_value(cv, base_counter + lane as u64 + 1);
            }
            self.chunk_state = ChunkState::new(&self.key_words, base_counter + 8, self.flags);
            input = rest;
        }
        while input.len() > 4 * CHUNK_LEN {
            let (batch, rest) = input.split_at(4 * CHUNK_LEN);
            let base_counter = self.chunk_state.chunk_counter;
            let cvs = compress_chunks::<4>(batch, &self.key_words, base_counter, self.flags);
            for (lane, cv) in cvs.into_iter().enumerate() {
                self.add_chunk_chaining_value(cv, base_counter + lane as u64 + 1);
            }
            self.chunk_state = ChunkState::new(&self.key_words, base_counter + 4, self.flags);
            input = rest;
        }
        while input.len() > CHUNK_LEN {
            let (chunk_slice, rest) = input.split_at(CHUNK_LEN);
            let chunk: &[u8; CHUNK_LEN] = chunk_slice.try_into().expect("1024-byte chunk");
            let total_chunks = self.chunk_state.chunk_counter + 1;
            let chunk_cv = compress_single_chunk(
                chunk,
                &self.key_words,
                self.chunk_state.chunk_counter,
                self.flags,
            );
            self.add_chunk_chaining_value(chunk_cv, total_chunks);
            self.chunk_state = ChunkState::new(&self.key_words, total_chunks, self.flags);
            input = rest;
        }

        if !input.is_empty() {
            self.chunk_state.update(input);
        }
        self
    }

    /// Absorb `input` using BLAKE3's exact chunk-tree parallelism across OS
    /// worker threads when `input` is large (`>= 256 KiB`). Produces the
    /// bit-identical digest to [`Self::update`].
    pub fn update_parallel(&mut self, input: &[u8]) -> &mut Hasher {
        self.update_parallel_with_limit(input, 16)
    }

    #[cfg(target_arch = "wasm32")]
    pub(crate) fn update_parallel_with_limit(&mut self, input: &[u8], _: usize) -> &mut Hasher {
        self.update(input)
    }

    /// Fold a complete aligned `2^k`-chunk subtree CV into `cv_stack`.
    /// When `self.chunk_state.chunk_counter` is a multiple of `2^k`, calling
    /// this with `total_subtrees = (new_chunk_counter >> k)` performs the exact
    /// same parent merges at heights `>= k` as calling `add_chunk_chaining_value`
    /// on all `2^k` individual chunks.
    #[cfg(not(target_arch = "wasm32"))]
    fn add_subtree_chaining_value(&mut self, mut new_cv: [u32; 8], mut total_subtrees: u64) {
        while total_subtrees & 1 == 0 {
            new_cv = parent_cv(self.pop_stack(), new_cv, &self.key_words, self.flags);
            total_subtrees >>= 1;
        }
        self.push_stack(new_cv);
    }

    /// Absorb `input` using BLAKE3's exact chunk-tree parallelism across OS
    /// worker threads when `input` is large (`>= 256 KiB`). Produces the
    /// bit-identical digest to [`Self::update`].
    #[cfg(not(target_arch = "wasm32"))]
    pub(crate) fn update_parallel_with_limit(
        &mut self,
        mut input: &[u8],
        limit: usize,
    ) -> &mut Hasher {
        const PARALLEL_THRESHOLD_CHUNKS: usize = 256;
        if limit <= 1 || input.len() <= PARALLEL_THRESHOLD_CHUNKS * CHUNK_LEN {
            return self.update(input);
        }
        if self.chunk_state.len() > 0 {
            if self.chunk_state.len() == CHUNK_LEN {
                let chunk_cv = self.chunk_state.output().chaining_value();
                let total_chunks = self.chunk_state.chunk_counter + 1;
                self.add_chunk_chaining_value(chunk_cv, total_chunks);
                self.chunk_state = ChunkState::new(&self.key_words, total_chunks, self.flags);
            } else {
                let want = CHUNK_LEN - self.chunk_state.len();
                let take = want.min(input.len());
                self.chunk_state.update(&input[..take]);
                input = &input[take..];
                if input.is_empty() {
                    return self;
                }
                let chunk_cv = self.chunk_state.output().chaining_value();
                let total_chunks = self.chunk_state.chunk_counter + 1;
                self.add_chunk_chaining_value(chunk_cv, total_chunks);
                self.chunk_state = ChunkState::new(&self.key_words, total_chunks, self.flags);
            }
        }
        // Align `chunk_counter` to a `SUBTREE_CHUNKS` (64) boundary so each
        // worker can fold its own complete 64-chunk subtrees in parallel.
        let rem_align = (self.chunk_state.chunk_counter as usize) & (SUBTREE_CHUNKS - 1);
        if rem_align != 0 {
            let need_chunks = SUBTREE_CHUNKS - rem_align;
            let need_bytes = need_chunks * CHUNK_LEN;
            if input.len() <= need_bytes {
                return self.update(input);
            }
            let (prefix, rest) = input.split_at(need_bytes);
            self.update(prefix);
            let chunk_cv = self.chunk_state.output().chaining_value();
            let total_chunks = self.chunk_state.chunk_counter + 1;
            self.add_chunk_chaining_value(chunk_cv, total_chunks);
            self.chunk_state = ChunkState::new(&self.key_words, total_chunks, self.flags);
            input = rest;
        }
        let total_subtrees = ((input.len() - 1) / CHUNK_LEN) / SUBTREE_CHUNKS;
        if total_subtrees < PARALLEL_THRESHOLD_CHUNKS / SUBTREE_CHUNKS {
            return self.update(input);
        }
        let threads = std::thread::available_parallelism()
            .map(usize::from)
            .unwrap_or(1)
            .min(limit)
            .min(16)
            .min(total_subtrees);
        if threads <= 1 {
            return self.update(input);
        }
        let total_full_chunks = total_subtrees * SUBTREE_CHUNKS;
        let (full_bytes, tail) = input.split_at(total_full_chunks * CHUNK_LEN);
        let base_counter = self.chunk_state.chunk_counter;
        let base_subtree = base_counter / (SUBTREE_CHUNKS as u64);
        let key_words = self.key_words;
        let flags = self.flags;
        let mut subtree_cvs = vec![[0u32; 8]; total_subtrees];
        let subtrees_per_worker = total_subtrees.div_ceil(threads);
        let complete = std::thread::scope(|scope| {
            let mut rem_bytes = full_bytes;
            let mut rem_cvs = subtree_cvs.as_mut_slice();
            let mut cur_counter = base_counter;
            for _ in 0..threads.saturating_sub(1) {
                if rem_cvs.is_empty() {
                    break;
                }
                let take_subtrees = subtrees_per_worker.min(rem_cvs.len());
                let take_chunks = take_subtrees * SUBTREE_CHUNKS;
                let (w_bytes, next_bytes) = rem_bytes.split_at(take_chunks * CHUNK_LEN);
                let (w_cvs, next_cvs) = rem_cvs.split_at_mut(take_subtrees);
                let w_counter = cur_counter;
                if std::thread::Builder::new()
                    .spawn_scoped(scope, move || {
                        compress_subtrees_contiguous(w_bytes, &key_words, w_counter, flags, w_cvs);
                    })
                    .is_err()
                {
                    return false;
                }
                rem_bytes = next_bytes;
                rem_cvs = next_cvs;
                cur_counter += take_chunks as u64;
            }
            if !rem_cvs.is_empty() {
                compress_subtrees_contiguous(rem_bytes, &key_words, cur_counter, flags, rem_cvs);
            }
            true
        });
        // Scope joins every helper before any result enters the stream.
        // On spawn refusal only the alignment prefix has been committed.
        if !complete {
            return self.update(input);
        }
        for (i, cv) in subtree_cvs.into_iter().enumerate() {
            self.add_subtree_chaining_value(cv, base_subtree + i as u64 + 1);
        }
        self.chunk_state = ChunkState::new(
            &self.key_words,
            base_counter + total_full_chunks as u64,
            self.flags,
        );
        self.update(tail)
    }

    /// Absorb a scatter-gather list of byte slices using exact BLAKE3
    /// chunk-tree parallelism without copying the concatenated stream.
    /// Produces the bit-identical digest to calling [`Self::update`] on each
    /// slice in order.
    #[cfg(target_arch = "wasm32")]
    pub fn update_slices_parallel(&mut self, slices: &[&[u8]]) -> &mut Hasher {
        for slice in slices {
            self.update(slice);
        }
        self
    }

    /// Absorb a scatter-gather list of byte slices using exact BLAKE3
    /// chunk-tree parallelism without copying the concatenated stream.
    /// Produces the bit-identical digest to calling [`Self::update`] on each
    /// slice in order.
    #[cfg(not(target_arch = "wasm32"))]
    pub fn update_slices_parallel(&mut self, slices: &[&[u8]]) -> &mut Hasher {
        const PARALLEL_THRESHOLD_CHUNKS: usize = 256;
        let mut offsets = Vec::with_capacity(slices.len() + 1);
        let mut total_len = 0usize;
        offsets.push(0usize);
        for slice in slices {
            total_len = total_len.saturating_add(slice.len());
            offsets.push(total_len);
        }
        if total_len == 0 {
            return self;
        }
        if total_len <= PARALLEL_THRESHOLD_CHUNKS * CHUNK_LEN {
            for slice in slices {
                self.update(slice);
            }
            return self;
        }
        let mut start_byte = 0usize;
        if self.chunk_state.len() > 0 {
            if self.chunk_state.len() == CHUNK_LEN {
                let chunk_cv = self.chunk_state.output().chaining_value();
                let total_chunks = self.chunk_state.chunk_counter + 1;
                self.add_chunk_chaining_value(chunk_cv, total_chunks);
                self.chunk_state = ChunkState::new(&self.key_words, total_chunks, self.flags);
            } else {
                let want = CHUNK_LEN - self.chunk_state.len();
                if total_len <= want {
                    for slice in slices {
                        self.update(slice);
                    }
                    return self;
                }
                let mut left = want;
                for slice in slices {
                    if left == 0 {
                        break;
                    }
                    let take = left.min(slice.len());
                    if take > 0 {
                        self.chunk_state.update(&slice[..take]);
                        left -= take;
                    }
                }
                let chunk_cv = self.chunk_state.output().chaining_value();
                let total_chunks = self.chunk_state.chunk_counter + 1;
                self.add_chunk_chaining_value(chunk_cv, total_chunks);
                self.chunk_state = ChunkState::new(&self.key_words, total_chunks, self.flags);
                start_byte = want;
            }
        }
        // Align `chunk_counter` to a `SUBTREE_CHUNKS` (64) boundary so each
        // worker folds complete 64-chunk subtrees locally in parallel.
        let rem_align = (self.chunk_state.chunk_counter as usize) & (SUBTREE_CHUNKS - 1);
        if rem_align != 0 {
            let need_bytes = (SUBTREE_CHUNKS - rem_align) * CHUNK_LEN;
            if total_len - start_byte <= need_bytes {
                let mut si = offsets
                    .partition_point(|&o| o <= start_byte)
                    .saturating_sub(1);
                let mut off = start_byte - offsets[si];
                while si < slices.len() {
                    if off < slices[si].len() {
                        self.update(&slices[si][off..]);
                    }
                    si += 1;
                    off = 0;
                }
                return self;
            }
            let mut left = need_bytes;
            let mut si = offsets
                .partition_point(|&o| o <= start_byte)
                .saturating_sub(1);
            let mut off = start_byte - offsets[si];
            while left > 0 {
                while si < slices.len() && off == slices[si].len() {
                    si += 1;
                    off = 0;
                }
                let take = left.min(slices[si].len() - off);
                self.update(&slices[si][off..off + take]);
                off += take;
                left -= take;
            }
            let chunk_cv = self.chunk_state.output().chaining_value();
            let total_chunks = self.chunk_state.chunk_counter + 1;
            self.add_chunk_chaining_value(chunk_cv, total_chunks);
            self.chunk_state = ChunkState::new(&self.key_words, total_chunks, self.flags);
            start_byte += need_bytes;
        }
        let remaining = total_len - start_byte;
        let total_subtrees = ((remaining - 1) / CHUNK_LEN) / SUBTREE_CHUNKS;
        let threads = std::thread::available_parallelism()
            .map(usize::from)
            .unwrap_or(1)
            .min(16)
            .min(total_subtrees);
        if total_subtrees < PARALLEL_THRESHOLD_CHUNKS / SUBTREE_CHUNKS || threads <= 1 {
            let mut si = offsets
                .partition_point(|&o| o <= start_byte)
                .saturating_sub(1);
            let mut off = start_byte - offsets[si];
            while si < slices.len() {
                if off < slices[si].len() {
                    self.update(&slices[si][off..]);
                }
                si += 1;
                off = 0;
            }
            return self;
        }
        let total_full_chunks = total_subtrees * SUBTREE_CHUNKS;
        let base_counter = self.chunk_state.chunk_counter;
        let base_subtree = base_counter / (SUBTREE_CHUNKS as u64);
        let key_words = self.key_words;
        let flags = self.flags;
        let mut subtree_cvs = vec![[0u32; 8]; total_subtrees];
        let subtrees_per_worker = total_subtrees.div_ceil(threads);
        let offsets_ref = offsets.as_slice();
        std::thread::scope(|scope| {
            let mut rem_cvs = subtree_cvs.as_mut_slice();
            let mut cur_subtree = 0usize;
            let mut handles = Vec::with_capacity(threads.saturating_sub(1));
            for _ in 0..threads.saturating_sub(1) {
                if rem_cvs.is_empty() {
                    break;
                }
                let take_subtrees = subtrees_per_worker.min(rem_cvs.len());
                let (w_cvs, next_cvs) = rem_cvs.split_at_mut(take_subtrees);
                let w_start_byte = start_byte + cur_subtree * SUBTREE_CHUNKS * CHUNK_LEN;
                let w_counter = base_counter + (cur_subtree * SUBTREE_CHUNKS) as u64;
                handles.push(scope.spawn(move || {
                    compress_subtrees_slices(
                        slices,
                        offsets_ref,
                        w_start_byte,
                        &key_words,
                        w_counter,
                        flags,
                        w_cvs,
                    );
                }));
                rem_cvs = next_cvs;
                cur_subtree += take_subtrees;
            }
            if !rem_cvs.is_empty() {
                let w_start_byte = start_byte + cur_subtree * SUBTREE_CHUNKS * CHUNK_LEN;
                let w_counter = base_counter + (cur_subtree * SUBTREE_CHUNKS) as u64;
                compress_subtrees_slices(
                    slices,
                    offsets_ref,
                    w_start_byte,
                    &key_words,
                    w_counter,
                    flags,
                    rem_cvs,
                );
            }
            for h in handles {
                let _ = h.join();
            }
        });
        for (i, cv) in subtree_cvs.into_iter().enumerate() {
            self.add_subtree_chaining_value(cv, base_subtree + i as u64 + 1);
        }
        self.chunk_state = ChunkState::new(
            &self.key_words,
            base_counter + total_full_chunks as u64,
            self.flags,
        );
        let tail_start = start_byte + total_full_chunks * CHUNK_LEN;
        let mut si = offsets
            .partition_point(|&o| o <= tail_start)
            .saturating_sub(1);
        let mut off = tail_start - offsets[si];
        while si < slices.len() {
            if off < slices[si].len() {
                self.update(&slices[si][off..]);
            }
            si += 1;
            off = 0;
        }
        self
    }

    /// Default-length (32-byte) digest. Does not consume the hasher.
    pub fn finalize(&self) -> [u8; OUT_LEN] {
        let mut out = [0u8; OUT_LEN];
        self.finalize_xof(&mut out);
        out
    }

    /// Extendable output (spec §2.6): fill `out` — of any length — with the
    /// XOF stream. A prefix of a longer output equals the shorter output.
    pub fn finalize_xof(&self, out: &mut [u8]) {
        // Fold the stack right-to-left into a chain of parent Outputs; the
        // topmost (final) Output gets the ROOT flag inside root_output_bytes.
        let mut output = self.chunk_state.output();
        let mut parent_nodes_remaining = self.cv_stack.len();
        while parent_nodes_remaining > 0 {
            parent_nodes_remaining -= 1;
            output = parent_output(
                self.cv_stack[parent_nodes_remaining],
                output.chaining_value(),
                &self.key_words,
                self.flags,
            );
        }
        output.root_output_bytes(out);
    }
}

impl Default for Hasher {
    fn default() -> Hasher {
        Hasher::new()
    }
}

/// One-shot regular BLAKE3 hash of `input` (spec §2.4).
///
/// Unkeyed hashing is not something the program does — every digest names a domain —
/// so this has no caller outside `mod tests`. Retained for the same reason as
/// [`Hasher::new_keyed`]: the official vectors check the one-shot result against the
/// incremental one on every row (a digest that agreed with itself under one path only
/// would hide a chunk-boundary bug), and `ci/PARITY_LEDGER.txt` has an L2
/// `BLAKE3.hash` row resting on that.
#[cfg_attr(not(test), allow(dead_code))]
pub fn hash(input: &[u8]) -> [u8; OUT_LEN] {
    Hasher::new().update(input).finalize()
}

#[cfg(not(target_arch = "wasm32"))]
const SUBTREE_CHUNKS: usize = 64;

#[cfg(not(target_arch = "wasm32"))]
fn fold_subtree_64(
    cvs: &mut [[u32; 8]; SUBTREE_CHUNKS],
    key_words: &[u32; 8],
    flags: u32,
) -> [u32; 8] {
    let mut len = SUBTREE_CHUNKS;
    while len > 1 {
        let half = len / 2;
        for i in 0..half {
            cvs[i] = parent_cv(cvs[2 * i], cvs[2 * i + 1], key_words, flags);
        }
        len = half;
    }
    cvs[0]
}

#[cfg(not(target_arch = "wasm32"))]
fn compress_subtrees_contiguous(
    mut input: &[u8],
    key_words: &[u32; 8],
    mut counter: u64,
    flags: u32,
    out_subtrees: &mut [[u32; 8]],
) {
    let mut buf = [[0u32; 8]; SUBTREE_CHUNKS];
    for slot in out_subtrees.iter_mut() {
        let mut idx = 0usize;
        #[cfg(target_feature = "avx2")]
        while idx + 8 <= SUBTREE_CHUNKS {
            let (batch, rest) = input.split_at(8 * CHUNK_LEN);
            let cvs = compress_chunks::<8>(batch, key_words, counter, flags);
            buf[idx..idx + 8].copy_from_slice(&cvs);
            counter += 8;
            idx += 8;
            input = rest;
        }
        while idx + 4 <= SUBTREE_CHUNKS {
            let (batch, rest) = input.split_at(4 * CHUNK_LEN);
            let cvs = compress_chunks::<4>(batch, key_words, counter, flags);
            buf[idx..idx + 4].copy_from_slice(&cvs);
            counter += 4;
            idx += 4;
            input = rest;
        }
        *slot = fold_subtree_64(&mut buf, key_words, flags);
    }
}

#[cfg(not(target_arch = "wasm32"))]
fn compress_subtrees_slices(
    slices: &[&[u8]],
    offsets: &[usize],
    start_byte: usize,
    key_words: &[u32; 8],
    mut counter: u64,
    flags: u32,
    out_subtrees: &mut [[u32; 8]],
) {
    let mut si = offsets
        .partition_point(|&o| o <= start_byte)
        .saturating_sub(1);
    let mut off = start_byte - offsets[si];
    let mut scratch = [0u8; CHUNK_LEN];
    let mut buf = [[0u32; 8]; SUBTREE_CHUNKS];
    for slot in out_subtrees.iter_mut() {
        let mut idx = 0usize;
        while idx < SUBTREE_CHUNKS {
            while si < slices.len() && off == slices[si].len() {
                si += 1;
                off = 0;
            }
            let avail = slices[si].len() - off;
            let rem = SUBTREE_CHUNKS - idx;
            #[cfg(target_feature = "avx2")]
            if rem >= 8 && avail >= 8 * CHUNK_LEN {
                let batch = &slices[si][off..off + 8 * CHUNK_LEN];
                let cvs = compress_chunks::<8>(batch, key_words, counter, flags);
                buf[idx..idx + 8].copy_from_slice(&cvs);
                off += 8 * CHUNK_LEN;
                counter += 8;
                idx += 8;
                continue;
            }
            if rem >= 4 && avail >= 4 * CHUNK_LEN {
                let batch = &slices[si][off..off + 4 * CHUNK_LEN];
                let cvs = compress_chunks::<4>(batch, key_words, counter, flags);
                buf[idx..idx + 4].copy_from_slice(&cvs);
                off += 4 * CHUNK_LEN;
                counter += 4;
                idx += 4;
                continue;
            }
            if avail >= CHUNK_LEN {
                let chunk: &[u8; CHUNK_LEN] = slices[si][off..off + CHUNK_LEN]
                    .try_into()
                    .expect("1024-byte chunk");
                buf[idx] = compress_single_chunk(chunk, key_words, counter, flags);
                off += CHUNK_LEN;
                counter += 1;
                idx += 1;
                continue;
            }
            let mut filled = 0usize;
            while filled < CHUNK_LEN {
                while si < slices.len() && off == slices[si].len() {
                    si += 1;
                    off = 0;
                }
                let take = (CHUNK_LEN - filled).min(slices[si].len() - off);
                scratch[filled..filled + take].copy_from_slice(&slices[si][off..off + take]);
                filled += take;
                off += take;
            }
            buf[idx] = compress_single_chunk(&scratch, key_words, counter, flags);
            counter += 1;
            idx += 1;
        }
        *slot = fold_subtree_64(&mut buf, key_words, flags);
    }
}

#[cfg(test)]
mod tests {
    use super::{CHUNK_LEN, ChunkState, Hasher, KEY_LEN, OUT_LEN, hash};

    /// Key and context constants from the official test-vector JSON header
    /// (mirrored in the fixture's `# provenance:` lines).
    const TEST_KEY: &[u8; KEY_LEN] = b"whats the Elvish word for friend";
    const TEST_CONTEXT: &str = "BLAKE3 2019-12-27 16:29:52 test vectors context";

    /// Extended output length used by every official vector.
    const XOF_LEN: usize = 131;

    const FIXTURE: &str = include_str!("../fixtures/blake3_vectors.txt");

    fn hex_encode(bytes: &[u8]) -> String {
        const DIGITS: &[u8; 16] = b"0123456789abcdef";
        let mut s = String::with_capacity(bytes.len() * 2);
        for &b in bytes {
            s.push(DIGITS[(b >> 4) as usize] as char);
            s.push(DIGITS[(b & 0x0F) as usize] as char);
        }
        s
    }

    /// The official vectors' input: the repeating byte pattern 0,1,...,250,
    /// modulus 251 (prime, so it never aligns with a block boundary).
    fn test_input(len: usize) -> Vec<u8> {
        (0..len).map(|i| (i % 251) as u8).collect()
    }

    struct Vector {
        input_len: usize,
        hash_hex: String,
        keyed_hash_hex: String,
        derive_key_hex: String,
    }

    fn parse_fixture() -> Vec<Vector> {
        parse_text(FIXTURE)
    }

    fn parse_text(text: &str) -> Vec<Vector> {
        let mut vectors = Vec::new();
        let mut saw_schema = false;
        for line in text.lines() {
            let line = line.trim();
            if line == "# schema fln-blake3-vectors/1" {
                saw_schema = true;
            }
            if line.is_empty() || line.starts_with('#') {
                continue;
            }
            let mut fields = line.split('|');
            let input_len = fields
                .next()
                .expect("split yields at least one field")
                .parse::<usize>()
                .expect("fixture input_len parses");
            let mut hex = || fields.next().expect("fixture row has 4 fields").to_owned();
            let vector = Vector {
                input_len,
                hash_hex: hex(),
                keyed_hash_hex: hex(),
                derive_key_hex: hex(),
            };
            // A fifth field is not a longer row, it is an unreviewed edit: the row
            // grammar is exactly four fields, so trailing content must not be dropped
            // on the floor.
            assert!(
                fields.next().is_none(),
                "fixture row for len {} has trailing fields",
                vector.input_len
            );
            vectors.push(vector);
        }
        assert!(saw_schema, "fixture missing schema line");
        assert!(!vectors.is_empty(), "fixture has no vector rows");
        vectors
    }

    /// Verify our implementation against a fixture's expectations, returning every
    /// disagreement rather than panicking on the first.
    ///
    /// The real suite calls this on the checked-in fixture and requires the result to
    /// be empty. `the_vector_checker_catches_planted_drift` calls it on deliberately
    /// damaged copies and requires the result to be non-empty — which is the only way
    /// to know that a green run here means anything at all (bead franken_lean-rps; the
    /// unverified-checker gap cod_3 flagged on qm13).
    fn verify_against(vectors: &[Vector]) -> Vec<String> {
        let mut mismatches = Vec::new();
        let mut check = |what: &str, len: usize, ours: String, expected: &str| {
            if ours != expected {
                mismatches.push(format!("{what} mismatch at len {len}"));
            }
        };
        for v in vectors {
            let input = test_input(v.input_len);
            let mut xof = [0u8; XOF_LEN];

            let hasher = {
                let mut h = Hasher::new();
                h.update(&input);
                h
            };
            hasher.finalize_xof(&mut xof);
            check("hash xof", v.input_len, hex_encode(&xof), &v.hash_hex);
            check(
                "hash prefix",
                v.input_len,
                hex_encode(&hasher.finalize()),
                &v.hash_hex[..OUT_LEN * 2],
            );
            check(
                "one-shot hash",
                v.input_len,
                hex_encode(&hash(&input)),
                &v.hash_hex[..OUT_LEN * 2],
            );

            let keyed = {
                let mut h = Hasher::new_keyed(TEST_KEY);
                h.update(&input);
                h
            };
            keyed.finalize_xof(&mut xof);
            check(
                "keyed xof",
                v.input_len,
                hex_encode(&xof),
                &v.keyed_hash_hex,
            );
            check(
                "keyed prefix",
                v.input_len,
                hex_encode(&keyed.finalize()),
                &v.keyed_hash_hex[..OUT_LEN * 2],
            );

            let derive = {
                let mut h = Hasher::new_derive_key(TEST_CONTEXT);
                h.update(&input);
                h
            };
            derive.finalize_xof(&mut xof);
            check(
                "derive_key xof",
                v.input_len,
                hex_encode(&xof),
                &v.derive_key_hex,
            );
            check(
                "derive_key prefix",
                v.input_len,
                hex_encode(&derive.finalize()),
                &v.derive_key_hex[..OUT_LEN * 2],
            );
        }
        mismatches
    }

    /// The vectors are only meaningful for the input they were generated over, so the
    /// input convention is pinned against the fixture's own header rather than left as
    /// two independent statements that can drift.
    ///
    /// They had already drifted: the header read `0,1,...,249` while the code uses
    /// modulus 251, i.e. `0,1,...,250`. The code is right — all 35 vectors match, and
    /// the official BLAKE3 set is defined over a repeating sequence of 251 bytes — so
    /// the header was corrected. The generator that emits that header,
    /// `scripts/extract/convert_blake3_vectors.py`, carried the same wrong text until
    /// bead `franken_lean-vv0r`; regenerating the fixture would have put it back, and
    /// this test would have caught it while pointing at the wrong file. The generator
    /// is now checked directly by
    /// [`the_generator_emits_the_header_this_test_pins`], so the artifact and the
    /// thing that produces it are both guarded.
    #[test]
    fn the_input_pattern_matches_the_fixtures_own_header() {
        let header = FIXTURE
            .lines()
            .find(|line| line.contains("repeating pattern"))
            .expect("the fixture documents its input pattern");
        let highest: usize = header
            .split("0,1,...,")
            .nth(1)
            .and_then(|rest| rest.split(&[',', ' '][..]).next())
            .and_then(|value| value.parse().ok())
            .expect("the header names the highest byte value");
        let modulus = highest + 1;
        assert_eq!(modulus, 251, "the official set repeats every 251 bytes");

        let input = test_input(modulus + 3);
        assert_eq!(input[0], 0);
        assert_eq!(
            input[highest], highest as u8,
            "the pattern reaches its highest byte"
        );
        assert_eq!(input[modulus], 0, "and wraps immediately after it");
        assert_eq!(input[modulus + 1], 1);
    }

    /// The GENERATOR must emit the header the test above pins, not merely the
    /// checked-in artifact.
    ///
    /// `the_input_pattern_matches_the_fixtures_own_header` guards the fixture. That is
    /// one join; the other is the script that writes the fixture, and it was wrong for
    /// as long as the fixture was — the artifact got repaired and the thing that
    /// produces it did not (bead `franken_lean-vv0r`). A regeneration would have
    /// silently restored the drift, the artifact-side test would have gone red, and it
    /// would have named the fixture rather than the script that broke it.
    ///
    /// So this reads the generator's own emitted string. It fails at the source, and it
    /// fails BEFORE anyone regenerates rather than after.
    #[test]
    fn the_generator_emits_the_header_this_test_pins() {
        let root = fln_core::checked_workspace_root!();
        const GENERATOR: &str = "scripts/extract/convert_blake3_vectors.py";
        let script = std::fs::read_to_string(root.join(GENERATOR))
            .map_err(|error| format!("cannot read {GENERATOR}: {error}"))
            .expect("the generator that produces the fixture is readable");

        assert!(
            script.contains("0,1,...,250,0,1,..."),
            "{GENERATOR} does not emit the input pattern the fixture header states and \
             this module's test_input implements. Regenerating the fixture would put \
             the wrong convention back into the artifact every other check trusts."
        );
        assert!(
            !script.contains("0,1,...,249"),
            "{GENERATOR} still carries the pre-vv0r pattern text somewhere; the \
             convention is one fact and every statement of it must agree"
        );

        // Negative control: a `contains` that matches anything proves nothing, and this
        // whole module exists because a check can look like verification without being
        // one.
        assert!(
            !script.contains("0,1,...,we-never-wrote-this"),
            "the containment check matches text that was never written, so it cannot \
             distinguish a correct generator from any other file"
        );
    }

    /// Prove the goldens are load-bearing rather than decorative.
    ///
    /// A checked-in vector file and a passing suite are not the same claim: the suite
    /// could be comparing a field it never reads, or the file could drift and nothing
    /// would notice. So every plant below damages a copy of the real fixture by the
    /// smallest edit that matters — one hex digit, which is one bit of one digest —
    /// and requires the checker to report it, naming the field it belongs to.
    ///
    /// The checked-in file is never touched: the plants run on in-memory copies.
    #[test]
    fn the_vector_checker_catches_planted_drift() {
        let vectors = parse_fixture();
        assert!(
            verify_against(&vectors).is_empty(),
            "the unmutated fixture must be clean before planting anything"
        );

        // One bit of one digest, in each of the three modes, on a mid-corpus row so
        // the plant is not special-cased by an empty or single-block input.
        let row = vectors
            .iter()
            .position(|v| v.input_len == 1024)
            .expect("the official set has a 1024-byte case");

        for (field, mutate) in [
            (
                "hash xof",
                (|v: &mut Vector| v.hash_hex = flip_one_bit(&v.hash_hex)) as fn(&mut Vector),
            ),
            ("keyed xof", |v: &mut Vector| {
                v.keyed_hash_hex = flip_one_bit(&v.keyed_hash_hex)
            }),
            ("derive_key xof", |v: &mut Vector| {
                v.derive_key_hex = flip_one_bit(&v.derive_key_hex)
            }),
        ] {
            let mut planted = clone_vectors(&vectors);
            mutate(&mut planted[row]);
            let caught = verify_against(&planted);
            assert!(
                caught.iter().any(|m| m.starts_with(field)),
                "a one-bit change to {field} at len 1024 was NOT caught; the golden is \
                 decorative. Reported: {caught:?}"
            );
        }

        // The prefix comparisons are separate assertions from the xof ones, so a plant
        // inside the first OUT_LEN bytes must be caught twice — once as the extended
        // output and once as the 32-byte digest. If only one fires, one of the two
        // comparisons is not reading what it claims to.
        let mut planted = clone_vectors(&vectors);
        planted[row].hash_hex = flip_one_bit_at(&planted[row].hash_hex, 0);
        let caught = verify_against(&planted);
        assert!(
            caught.iter().any(|m| m.starts_with("hash xof")),
            "leading-byte plant escaped the xof comparison: {caught:?}"
        );
        assert!(
            caught.iter().any(|m| m.starts_with("hash prefix")),
            "leading-byte plant escaped the 32-byte digest comparison: {caught:?}"
        );
        assert!(
            caught.iter().any(|m| m.starts_with("one-shot hash")),
            "leading-byte plant escaped the one-shot comparison: {caught:?}"
        );

        // A plant BEYOND the 32-byte digest must be caught by the xof comparison only:
        // this is what proves the extended output is genuinely checked rather than the
        // digest being compared twice under two names.
        let mut planted = clone_vectors(&vectors);
        planted[row].hash_hex = flip_one_bit_at(&planted[row].hash_hex, OUT_LEN * 2 + 4);
        let caught = verify_against(&planted);
        assert!(
            caught.iter().any(|m| m.starts_with("hash xof")),
            "a plant past the digest escaped the xof comparison entirely: {caught:?}"
        );
        assert!(
            !caught.iter().any(|m| m.starts_with("hash prefix")),
            "a plant past the digest was reported against the digest: {caught:?}"
        );

        // Every row is checked, not just the first: plant in the last row too.
        let last = vectors.len() - 1;
        let mut planted = clone_vectors(&vectors);
        planted[last].keyed_hash_hex = flip_one_bit(&planted[last].keyed_hash_hex);
        assert!(
            !verify_against(&planted).is_empty(),
            "a plant in the final row was not checked at all"
        );
    }

    /// Structural damage to the fixture is caught by the parser, not silently
    /// tolerated: a dropped row, an extra row, a short row, a trailing field, or a
    /// missing schema line all fail. Each plant runs in its own process because the
    /// parser's contract is to panic, and a panic is the observable being tested.
    #[test]
    fn the_fixture_parser_rejects_structural_damage() {
        const CHILD: &str = "FLN_BLAKE3_FIXTURE_PLANT";
        if let Ok(plant) = std::env::var(CHILD) {
            let mut text = FIXTURE.to_string();
            match plant.as_str() {
                "drop-row" => {
                    let at = text.rfind("\n1024|").expect("the 1024 row exists");
                    let end = text[at + 1..].find('\n').expect("row ends") + at + 1;
                    text.replace_range(at..end, "");
                }
                "short-row" => {
                    let at = text.rfind("\n1024|").expect("the 1024 row exists") + 1;
                    let end = text[at..].find('\n').expect("row ends") + at;
                    let row = text[at..end].to_string();
                    let trimmed = row.rsplit_once('|').expect("row has fields").0.to_string();
                    text.replace_range(at..end, &trimmed);
                }
                "trailing-field" => {
                    let at = text.rfind("\n1024|").expect("the 1024 row exists") + 1;
                    let end = text[at..].find('\n').expect("row ends") + at;
                    text.insert_str(end, "|deadbeef");
                }
                "no-schema" => {
                    text = text.replace("# schema fln-blake3-vectors/1", "# schema wrong/1");
                }
                "extra-row" => {
                    let at = text.rfind("\n1024|").expect("the 1024 row exists") + 1;
                    let end = text[at..].find('\n').expect("row ends") + at;
                    let row = text[at..=end].to_string();
                    text.insert_str(end + 1, &row);
                }
                other => panic!("unknown plant {other}"),
            }
            // Re-run the FULL contract over the damaged text, exactly as the suite
            // runs it over the real fixture.
            check_fixture_contract(&text);
            println!("PLANT SURVIVED: {plant}");
            return;
        }

        let executable = std::env::current_exe().expect("locate the test binary");
        for plant in [
            "drop-row",
            "extra-row",
            "short-row",
            "trailing-field",
            "no-schema",
        ] {
            let output = std::process::Command::new(&executable)
                .arg("--exact")
                .arg("blake3::tests::the_fixture_parser_rejects_structural_damage")
                .arg("--nocapture")
                .env(CHILD, plant)
                .output()
                .expect("launch fixture-plant child");
            let stdout = String::from_utf8_lossy(&output.stdout);
            assert!(
                !output.status.success() && !stdout.contains("PLANT SURVIVED"),
                "the `{plant}` plant survived the parser — the fixture's shape is not \
                 actually enforced.\nstdout={stdout}\nstderr={}",
                String::from_utf8_lossy(&output.stderr)
            );
        }
    }

    fn clone_vectors(vectors: &[Vector]) -> Vec<Vector> {
        vectors
            .iter()
            .map(|v| Vector {
                input_len: v.input_len,
                hash_hex: v.hash_hex.clone(),
                keyed_hash_hex: v.keyed_hash_hex.clone(),
                derive_key_hex: v.derive_key_hex.clone(),
            })
            .collect()
    }

    /// Flip the low bit of the first hex digit — one bit of the digest.
    fn flip_one_bit(hex: &str) -> String {
        flip_one_bit_at(hex, 0)
    }

    fn flip_one_bit_at(hex: &str, index: usize) -> String {
        let mut bytes = hex.as_bytes().to_vec();
        let digit = bytes[index] as char;
        let value = digit.to_digit(16).expect("fixture digits are hex");
        let flipped = value ^ 1;
        bytes[index] = std::char::from_digit(flipped, 16).expect("still hex") as u8;
        String::from_utf8(bytes).expect("ascii hex")
    }

    /// The whole contract the checked-in fixture must satisfy, in one place so the
    /// plants below exercise exactly what the suite enforces — not a subset of it.
    /// The first plant written here escaped by driving only the parser, which does
    /// not know how many rows the official set has.
    fn check_fixture_contract(text: &str) {
        let vectors = parse_text(text);
        assert_eq!(vectors.len(), 35, "official set has 35 cases");
        let mismatches = verify_against(&vectors);
        assert!(
            mismatches.is_empty(),
            "implementation disagrees with the official vectors: {mismatches:?}"
        );
    }

    #[test]
    fn official_vectors_all_modes() {
        check_fixture_contract(FIXTURE);
    }

    #[test]
    fn incremental_split_points_match_one_shot() {
        // Deterministic split sizes exercising sub-block, block, and chunk
        // boundaries; cycled until the input is consumed.
        const SPLITS: [usize; 12] = [1, 2, 3, 5, 7, 11, 13, 63, 64, 65, 127, 1000];
        for &len in &[0usize, 1, 1023, 1024, 1025, 3072, 5000] {
            let input = test_input(len);
            let one_shot = hash(&input);

            let mut h = Hasher::new();
            let mut offset = 0;
            let mut split_index = 0;
            while offset < input.len() {
                let take = SPLITS[split_index % SPLITS.len()].min(input.len() - offset);
                h.update(&input[offset..offset + take]);
                offset += take;
                split_index += 1;
            }
            assert_eq!(h.finalize(), one_shot, "split mismatch at len {len}");

            let mut byte_by_byte = Hasher::new();
            for &b in &input {
                byte_by_byte.update(&[b]);
            }
            assert_eq!(
                byte_by_byte.finalize(),
                one_shot,
                "byte-by-byte mismatch at len {len}"
            );
        }
    }

    #[test]
    fn xof_prefix_consistency() {
        let input = test_input(2049);
        let mut h = Hasher::new();
        h.update(&input);
        let mut long = [0u8; 301];
        h.finalize_xof(&mut long);
        for &prefix_len in &[0usize, 1, 31, 32, 33, 64, 65, 300] {
            let mut short = vec![0u8; prefix_len];
            h.finalize_xof(&mut short);
            assert_eq!(short[..], long[..prefix_len], "xof prefix {prefix_len}");
        }
    }

    #[test]
    fn multi_lane_matches_byte_by_byte_reference_across_chunk_and_lane_boundaries() {
        let mut lengths = Vec::new();
        for &(lo, hi) in &[
            (0usize, 132usize),
            (1020, 1028),
            (2044, 2052),
            (4092, 4102),
            (8188, 8198),
            (12284, 12294),
            (16380, 16390),
            (24572, 24582),
            (65532, 65540),
        ] {
            lengths.extend(lo..=hi);
        }

        for len in lengths {
            let input = test_input(len);

            // Reference: 1-byte updates never trigger the 1x/4x/8x batch paths
            // or the direct full-block `ChunkState` path.
            let mut ref_hash = Hasher::new();
            for &b in &input {
                ref_hash.update(&[b]);
            }
            let expected = ref_hash.finalize();

            // One-shot hits 8x, 4x, 1x, and direct full-block paths.
            assert_eq!(hash(&input), expected, "one-shot mismatch at len {len}");

            // Unaligned prefix + big batch + tail exercises partial-chunk flush
            // directly into unaligned 8x/4x/1x chunk counters.
            let split_a = (len / 7).min(313);
            let split_b = split_a + ((len - split_a) * 5 / 6);
            let mut streamed = Hasher::new();
            streamed.update(&input[..split_a]);
            // Intermediate finalize must not disturb subsequent updates.
            let _ = streamed.finalize();
            streamed.update(&input[split_a..split_b]);
            streamed.update(&input[split_b..]);
            assert_eq!(
                streamed.finalize(),
                expected,
                "unaligned streamed mismatch at len {len}"
            );
        }

        // Also check keyed_hash and derive_key across > 8 chunks + unaligned split.
        let large = test_input(20_000);
        let mut ref_keyed = Hasher::new_keyed(TEST_KEY);
        let mut ref_derived = Hasher::new_derive_key(TEST_CONTEXT);
        for &b in &large {
            ref_keyed.update(&[b]);
            ref_derived.update(&[b]);
        }
        let mut fast_keyed = Hasher::new_keyed(TEST_KEY);
        fast_keyed.update(&large);
        assert_eq!(fast_keyed.finalize(), ref_keyed.finalize());

        let mut fast_derived = Hasher::new_derive_key(TEST_CONTEXT);
        fast_derived.update(&large[..77]);
        fast_derived.update(&large[77..]);
        assert_eq!(fast_derived.finalize(), ref_derived.finalize());
    }

    #[test]
    fn multi_lane_matches_scalar_chunk_loop_and_reports_throughput() {
        fn scalar_hash(mut input: &[u8]) -> [u8; OUT_LEN] {
            let mut h = Hasher::new();
            while !input.is_empty() {
                if h.chunk_state.len() == CHUNK_LEN {
                    let chunk_cv = h.chunk_state.output().chaining_value();
                    let total_chunks = h.chunk_state.chunk_counter + 1;
                    h.add_chunk_chaining_value(chunk_cv, total_chunks);
                    h.chunk_state = ChunkState::new(&h.key_words, total_chunks, h.flags);
                }
                let want = CHUNK_LEN - h.chunk_state.len();
                let take = want.min(input.len());
                h.chunk_state.update(&input[..take]);
                input = &input[take..];
            }
            h.finalize()
        }

        let buf = test_input(256 * 1024);
        let rounds = if cfg!(debug_assertions) {
            1usize
        } else {
            64usize
        };

        let t0 = std::time::Instant::now();
        let mut scalar_out = [0u8; OUT_LEN];
        for _ in 0..rounds {
            scalar_out = std::hint::black_box(scalar_hash(std::hint::black_box(&buf)));
        }
        let scalar_dt = t0.elapsed();

        let t1 = std::time::Instant::now();
        let mut fast_out = [0u8; OUT_LEN];
        for _ in 0..rounds {
            fast_out = std::hint::black_box(hash(std::hint::black_box(&buf)));
        }
        let fast_dt = t1.elapsed();

        assert_eq!(fast_out, scalar_out);
        let total_mb = (buf.len() * rounds) as f64 / (1024.0 * 1024.0);
        eprintln!(
            "blake3 ({total_mb:.1} MiB, rounds={rounds}): scalar={:.2} MB/s ({:?}) multi_lane={:.2} MB/s ({:?}) speedup={:.2}x",
            total_mb / scalar_dt.as_secs_f64().max(1e-9),
            scalar_dt,
            total_mb / fast_dt.as_secs_f64().max(1e-9),
            fast_dt,
            scalar_dt.as_secs_f64() / fast_dt.as_secs_f64().max(1e-9),
        );
    }

    #[test]
    fn batched_app_and_single_block_derived_match_reference_bit_for_bit() {
        let key_words = super::derive_key_words_short("fln.expr_node/1");
        let pairs: [([u8; 32], [u8; 32]); 8] = std::array::from_fn(|i| {
            let a = std::array::from_fn(|j| ((i * 37 + j * 13 + 7) & 0xff) as u8);
            let b = std::array::from_fn(|j| ((i * 53 + j * 29 + 19) & 0xff) as u8);
            (a, b)
        });
        let batch8 = Hasher::hash_batch_n_app_derived::<8>(&key_words, 5, &pairs);
        let pairs4: [([u8; 32], [u8; 32]); 4] = std::array::from_fn(|i| pairs[i]);
        let batch4 = Hasher::hash_batch_n_app_derived::<4>(&key_words, 5, &pairs4);
        for i in 0..8 {
            let mut raw = [0u8; 65];
            raw[0] = 5;
            raw[1..33].copy_from_slice(&pairs[i].0);
            raw[33..65].copy_from_slice(&pairs[i].1);
            let mut h = Hasher::new_with_derived_key(key_words);
            h.update(&raw);
            let expected = h.finalize();
            assert_eq!(batch8[i], expected, "app batch8 lane {i}");
            assert_eq!(
                Hasher::hash_app_derived(&key_words, 5, &pairs[i].0, &pairs[i].1),
                expected,
                "app scalar lane {i}"
            );
            if i < 4 {
                assert_eq!(batch4[i], expected, "app batch4 lane {i}");
            }
        }

        let mut blocks = [[0u8; super::BLOCK_LEN]; 8];
        let lens: [u32; 8] = [0, 1, 5, 17, 32, 48, 63, 64];
        for (i, (block, &len)) in blocks.iter_mut().zip(&lens).enumerate() {
            for (j, byte) in block.iter_mut().enumerate().take(len as usize) {
                *byte = ((i * 41 + j * 17 + 3) & 0xff) as u8;
            }
        }
        let s8 = Hasher::hash_batch_n_single_block_derived::<8>(&key_words, &blocks, &lens);
        let blocks4: [[u8; super::BLOCK_LEN]; 4] = std::array::from_fn(|i| blocks[i]);
        let lens4: [u32; 4] = std::array::from_fn(|i| lens[i]);
        let s4 = Hasher::hash_batch_n_single_block_derived::<4>(&key_words, &blocks4, &lens4);
        for i in 0..8 {
            let mut h = Hasher::new_with_derived_key(key_words);
            h.update(&blocks[i][..(lens[i] as usize)]);
            let expected = h.finalize();
            assert_eq!(s8[i], expected, "single-block batch8 lane {i}");
            if i < 4 {
                assert_eq!(s4[i], expected, "single-block batch4 lane {i}");
            }
        }
    }

    #[test]
    fn parallel_update_and_scatter_gather_are_bit_identical_to_sequential() {
        let len = 600 * super::CHUNK_LEN + 317;
        let data: Vec<u8> = (0..len)
            .map(|i| ((i.wrapping_mul(131) ^ (i >> 7)) & 0xff) as u8)
            .collect();
        let key_words = super::derive_key_words_short("fln 2026 test parallel blake3");

        for prefix_len in [0usize, 1, 63, 64, 511, 1023, 1024, 1025] {
            let mut seq = Hasher::new_with_derived_key(key_words);
            seq.update(&data[..prefix_len]);
            seq.update(&data[prefix_len..]);
            let expected = seq.finalize();

            let mut par = Hasher::new_with_derived_key(key_words);
            par.update(&data[..prefix_len]);
            par.update_parallel(&data[prefix_len..]);
            assert_eq!(
                par.finalize(),
                expected,
                "update_parallel prefix={prefix_len}"
            );

            // Build irregular slices including empty slices, tiny 1..17B slices,
            // exact 1024B boundaries, and large multi-chunk slices.
            let mut slices: Vec<&[u8]> = Vec::new();
            let mut pos = prefix_len;
            let pattern = [
                0usize, 1, 0, 7, 13, 64, 500, 1024, 0, 5000, 17, 16384, 3, 65537,
            ];
            let mut step = 0usize;
            while pos < data.len() {
                let take = pattern[step % pattern.len()].min(data.len() - pos);
                slices.push(&data[pos..pos + take]);
                pos += take;
                step += 1;
            }
            let mut spar = Hasher::new_with_derived_key(key_words);
            spar.update(&data[..prefix_len]);
            spar.update_slices_parallel(&slices);
            assert_eq!(
                spar.finalize(),
                expected,
                "update_slices_parallel prefix={prefix_len}"
            );
        }
    }
}
