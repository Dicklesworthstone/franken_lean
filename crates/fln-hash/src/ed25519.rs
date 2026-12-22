//! Owned, `#![forbid(unsafe_code)]` RFC 8032 pure Ed25519 signatures over
//! Curve25519 / Edwards25519 (plan §3 D1; bead `fln-rc1218-bridge-program-gtxv.41`).
//!
//! Zero external crates. Uses our crate-internal FIPS 180-4 [`crate::sha512`].
//! Verification enforces strict canonical RFC 8032 / Wycheproof checks:
//! - Rejects non-canonical `S >= L` (eliminating signature malleability),
//! - Rejects non-canonical compressed coordinates `y >= p` and non-canonical
//!   `x == 0` with sign bit `1`,
//! - Rejects small-order public keys (`8 * A == O`) and small-order `R`
//!   (`8 * R == O`),
//! - Checks the exact un-cofactored group equation `[S]B == R + [k]A`.

use crate::sha512::Sha512;

const MASK51: u64 = (1u64 << 51) - 1;

/// Field element modulo `p = 2^255 - 19` in 5 unsigned 51-bit radix limbs.
#[derive(Clone, Copy, Debug)]
struct Fe25519([u64; 5]);

impl Fe25519 {
    const ZERO: Self = Self([0, 0, 0, 0, 0]);
    const ONE: Self = Self([1, 0, 0, 0, 0]);
    /// `d = -121665 / 121666 mod p`.
    const D: Self = Self([
        0x3_4dca_1359_78a3,
        0x1_a828_3b15_6ebd,
        0x5_e7a2_6001_c029,
        0x7_39c6_63a0_3cbb,
        0x5_2036_cee2_b6ff,
    ]);
    /// `2 * d mod p`.
    const D2: Self = Self([
        0x6_9b94_26b2_f159,
        0x3_5050_762a_dd7a,
        0x3_cf44_c003_8052,
        0x6_738c_c740_7977,
        0x2_406d_9dc5_6dff,
    ]);
    /// `sqrt(-1) = 2^((p - 1) / 4) mod p`.
    const SQRT_M1: Self = Self([
        0x6_1b27_4a0e_a0b0,
        0x0_d5a5_fc8f_189d,
        0x7_ef5e_9cbd_0c60,
        0x7_8595_a680_4c9e,
        0x2_b832_4804_fc1d,
    ]);

    #[inline]
    fn reduce_weak(mut h: [u64; 5]) -> Self {
        let mut c = h[0] >> 51;
        h[0] &= MASK51;
        h[1] += c;
        c = h[1] >> 51;
        h[1] &= MASK51;
        h[2] += c;
        c = h[2] >> 51;
        h[2] &= MASK51;
        h[3] += c;
        c = h[3] >> 51;
        h[3] &= MASK51;
        h[4] += c;
        c = h[4] >> 51;
        h[4] &= MASK51;
        h[0] += c * 19;
        c = h[0] >> 51;
        h[0] &= MASK51;
        h[1] += c;
        Self(h)
    }

    #[inline]
    fn add(self, rhs: Self) -> Self {
        Self::reduce_weak([
            self.0[0] + rhs.0[0],
            self.0[1] + rhs.0[1],
            self.0[2] + rhs.0[2],
            self.0[3] + rhs.0[3],
            self.0[4] + rhs.0[4],
        ])
    }

    #[inline]
    fn sub(self, rhs: Self) -> Self {
        // Add 4*p so subtraction never underflows for weak-reduced limbs (< 2^52).
        const P4_0: u64 = 4 * 0x7_ffff_ffff_ffed;
        const P4_I: u64 = 4 * 0x7_ffff_ffff_ffff;
        Self::reduce_weak([
            (self.0[0] + P4_0) - rhs.0[0],
            (self.0[1] + P4_I) - rhs.0[1],
            (self.0[2] + P4_I) - rhs.0[2],
            (self.0[3] + P4_I) - rhs.0[3],
            (self.0[4] + P4_I) - rhs.0[4],
        ])
    }

    #[inline]
    fn neg(self) -> Self {
        Self::ZERO.sub(self)
    }

    #[inline]
    fn mul(self, rhs: Self) -> Self {
        let a = self.0;
        let b = rhs.0;
        let a0 = a[0] as u128;
        let a1 = a[1] as u128;
        let a2 = a[2] as u128;
        let a3 = a[3] as u128;
        let a4 = a[4] as u128;
        let b0 = b[0] as u128;
        let b1 = b[1] as u128;
        let b2 = b[2] as u128;
        let b3 = b[3] as u128;
        let b4 = b[4] as u128;

        let b1_19 = b1 * 19;
        let b2_19 = b2 * 19;
        let b3_19 = b3 * 19;
        let b4_19 = b4 * 19;

        let mut t0 = a0 * b0 + a1 * b4_19 + a2 * b3_19 + a3 * b2_19 + a4 * b1_19;
        let mut t1 = a0 * b1 + a1 * b0 + a2 * b4_19 + a3 * b3_19 + a4 * b2_19;
        let mut t2 = a0 * b2 + a1 * b1 + a2 * b0 + a3 * b4_19 + a4 * b3_19;
        let mut t3 = a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0 + a4 * b4_19;
        let mut t4 = a0 * b4 + a1 * b3 + a2 * b2 + a3 * b1 + a4 * b0;

        let m = MASK51 as u128;
        let mut c = t0 >> 51;
        t0 &= m;
        t1 += c;
        c = t1 >> 51;
        t1 &= m;
        t2 += c;
        c = t2 >> 51;
        t2 &= m;
        t3 += c;
        c = t3 >> 51;
        t3 &= m;
        t4 += c;
        c = t4 >> 51;
        t4 &= m;
        t0 += c * 19;
        c = t0 >> 51;
        t0 &= m;
        t1 += c;

        Self([t0 as u64, t1 as u64, t2 as u64, t3 as u64, t4 as u64])
    }

    #[inline]
    fn sq(self) -> Self {
        self.mul(self)
    }

    #[inline]
    fn sq_n(mut self, n: usize) -> Self {
        for _ in 0..n {
            self = self.sq();
        }
        self
    }

    /// Returns `(x^(2^250 - 1), x^11)` via optimal addition chain.
    fn pow_chain_250(self) -> (Self, Self) {
        let t0 = self.sq(); // 2
        let t1 = t0.sq_n(2).mul(self); // 9
        let t2 = t1.mul(t0); // 11
        let t3 = t2.sq().mul(t1); // 2^5 - 1
        let t4 = t3.sq_n(5).mul(t3); // 2^10 - 1
        let t5 = t4.sq_n(10).mul(t4); // 2^20 - 1
        let t6 = t5.sq_n(20).mul(t5); // 2^40 - 1
        let t7 = t6.sq_n(10).mul(t4); // 2^50 - 1
        let t8 = t7.sq_n(50).mul(t7); // 2^100 - 1
        let t9 = t8.sq_n(100).mul(t8); // 2^200 - 1
        let t10 = t9.sq_n(50).mul(t7); // 2^250 - 1
        (t10, t2)
    }

    /// Multiplicative inverse `x^(p - 2) = x^(2^255 - 21) mod p`.
    fn invert(self) -> Self {
        let (t10, t2) = self.pow_chain_250();
        t10.sq_n(5).mul(t2)
    }

    /// `x^((p - 5) / 8) = x^(2^252 - 3) mod p`.
    fn pow22523(self) -> Self {
        let (t10, _) = self.pow_chain_250();
        t10.sq_n(2).mul(self)
    }

    /// Canonical 32-byte little-endian encoding in `[0, p - 1]`.
    fn to_bytes(self) -> [u8; 32] {
        let mut h = Self::reduce_weak(self.0).0;
        // One more pass ensures every limb < 2^51.
        h = Self::reduce_weak(h).0;

        // Constant-time conditional subtraction of p = 2^255 - 19.
        let mut q = (h[0] + 19) >> 51;
        q = (h[1] + q) >> 51;
        q = (h[2] + q) >> 51;
        q = (h[3] + q) >> 51;
        q = (h[4] + q) >> 51;

        h[0] += 19 * q;
        let mut c = h[0] >> 51;
        h[0] &= MASK51;
        h[1] += c;
        c = h[1] >> 51;
        h[1] &= MASK51;
        h[2] += c;
        c = h[2] >> 51;
        h[2] &= MASK51;
        h[3] += c;
        c = h[3] >> 51;
        h[3] &= MASK51;
        h[4] = (h[4] + c) & MASK51;

        let mut out = [0u8; 32];
        let mut acc: u128 = 0;
        let mut bits: u32 = 0;
        let mut byte_idx = 0usize;
        for limb in h {
            acc |= (limb as u128) << bits;
            bits += 51;
            while bits >= 8 && byte_idx < 32 {
                out[byte_idx] = (acc & 0xff) as u8;
                acc >>= 8;
                bits -= 8;
                byte_idx += 1;
            }
        }
        // Flush the final 7 bits (5 * 51 = 255 = 31 * 8 + 7) into out[31].
        if byte_idx < 32 {
            out[byte_idx] = (acc & 0xff) as u8;
        }
        out
    }

    /// Strict canonical decode of the low 255 bits; returns `None` if `y >= p`.
    fn from_bytes_canonical_y(bytes: &[u8; 32]) -> Option<Self> {
        let mut y = *bytes;
        y[31] &= 0x7f;

        // Check y < p = 2^255 - 19: top 31 bytes all 0xff (with byte[31]==0x7f) and byte[0] >= 0xed.
        let top_all_ones = y[31] == 0x7f && y[1..31].iter().all(|&b| b == 0xff);
        if top_all_ones && y[0] >= 0xed {
            return None;
        }

        let w0 = u64::from_le_bytes(y[0..8].try_into().unwrap());
        let w1 = u64::from_le_bytes(y[8..16].try_into().unwrap());
        let w2 = u64::from_le_bytes(y[16..24].try_into().unwrap());
        let w3 = u64::from_le_bytes(y[24..32].try_into().unwrap());

        let l0 = w0 & MASK51;
        let l1 = ((w0 >> 51) | (w1 << 13)) & MASK51;
        let l2 = ((w1 >> 38) | (w2 << 26)) & MASK51;
        let l3 = ((w2 >> 25) | (w3 << 39)) & MASK51;
        let l4 = (w3 >> 12) & MASK51;
        Some(Self([l0, l1, l2, l3, l4]))
    }

    fn is_zero(self) -> bool {
        ct_eq_32(&self.to_bytes(), &[0u8; 32])
    }

    fn is_negative(self) -> u8 {
        self.to_bytes()[0] & 1
    }

    fn eq_ct(self, rhs: Self) -> bool {
        ct_eq_32(&self.to_bytes(), &rhs.to_bytes())
    }
}

/// Constant-time 32-byte equality.
#[inline]
fn ct_eq_32(a: &[u8; 32], b: &[u8; 32]) -> bool {
    let mut diff = 0u8;
    for i in 0..32 {
        diff |= a[i] ^ b[i];
    }
    diff == 0
}

/// Extended twisted Edwards point `(X : Y : Z : T)` with `x = X/Z`, `y = Y/Z`,
/// `x*y = T/Z` on `-x^2 + y^2 = 1 + d * x^2 * y^2`.
#[derive(Clone, Copy, Debug)]
struct ExtPoint {
    x: Fe25519,
    y: Fe25519,
    z: Fe25519,
    t: Fe25519,
}

impl ExtPoint {
    const IDENTITY: Self = Self {
        x: Fe25519::ZERO,
        y: Fe25519::ONE,
        z: Fe25519::ONE,
        t: Fe25519::ZERO,
    };

    /// RFC 8032 standard base point `B`.
    const BASEPOINT: Self = Self {
        x: Fe25519([
            0x6_2d60_8f25_d51a,
            0x4_12a4_b4f6_592a,
            0x7_5b71_71a4_b31d,
            0x1_ff60_5271_18fe,
            0x2_1693_6d3c_d6e5,
        ]),
        y: Fe25519([
            0x6_6666_6666_6658,
            0x4_cccc_cccc_cccc,
            0x1_9999_9999_9999,
            0x3_3333_3333_3333,
            0x6_6666_6666_6666,
        ]),
        z: Fe25519::ONE,
        t: Fe25519([
            0x6_8ab3_a5b7_dda3,
            0x0_0eea_2a5e_adbb,
            0x2_af8d_f483_c27e,
            0x3_32b3_7527_4732,
            0x6_7875_f0fd_78b7,
        ]),
    };

    /// Complete unified addition formula (`a = -1`, Hisil-Wong-Carter-Dawson 2008).
    fn add(self, other: Self) -> Self {
        let a = self.y.sub(self.x).mul(other.y.sub(other.x));
        let b = self.y.add(self.x).mul(other.y.add(other.x));
        let c = self.t.mul(Fe25519::D2).mul(other.t);
        let d = self.z.add(self.z).mul(other.z);
        let e = b.sub(a);
        let f = d.sub(c);
        let g = d.add(c);
        let h = b.add(a);
        Self {
            x: e.mul(f),
            y: g.mul(h),
            z: f.mul(g),
            t: e.mul(h),
        }
    }

    fn double(self) -> Self {
        self.add(self)
    }

    /// Constant-time scalar multiplication `[scalar] * self` (little-endian 256-bit scalar).
    fn scalar_mul(self, scalar: &[u8; 32]) -> Self {
        let mut acc = Self::IDENTITY;
        let mut cur = self;
        for byte in scalar {
            for bit in 0..8 {
                let take = ((byte >> bit) & 1) as u64;
                let added = acc.add(cur);
                acc = Self::ct_select(acc, added, take);
                cur = cur.double();
            }
        }
        acc
    }

    #[inline]
    fn ct_select(a: Self, b: Self, choice: u64) -> Self {
        let mask = 0u64.wrapping_sub(choice & 1);
        let sel_fe = |u: Fe25519, v: Fe25519| {
            Fe25519([
                u.0[0] ^ (mask & (u.0[0] ^ v.0[0])),
                u.0[1] ^ (mask & (u.0[1] ^ v.0[1])),
                u.0[2] ^ (mask & (u.0[2] ^ v.0[2])),
                u.0[3] ^ (mask & (u.0[3] ^ v.0[3])),
                u.0[4] ^ (mask & (u.0[4] ^ v.0[4])),
            ])
        };
        Self {
            x: sel_fe(a.x, b.x),
            y: sel_fe(a.y, b.y),
            z: sel_fe(a.z, b.z),
            t: sel_fe(a.t, b.t),
        }
    }

    fn compress(self) -> [u8; 32] {
        let z_inv = self.z.invert();
        let x = self.x.mul(z_inv);
        let y = self.y.mul(z_inv);
        let mut out = y.to_bytes();
        out[31] |= x.is_negative() << 7;
        out
    }

    /// Strict canonical RFC 8032 §5.1.3 decompression.
    fn decompress_strict(bytes: &[u8; 32]) -> Option<Self> {
        let sign = bytes[31] >> 7;
        let y = Fe25519::from_bytes_canonical_y(bytes)?;
        let y2 = y.sq();
        let u = y2.sub(Fe25519::ONE);
        let v = Fe25519::D.mul(y2).add(Fe25519::ONE);

        // Candidate root x = u * v^3 * (u * v^7)^((p - 5) / 8).
        let v3 = v.sq().mul(v);
        let v7 = v3.sq().mul(v);
        let uv3 = u.mul(v3);
        let uv7 = u.mul(v7);
        let mut x = uv3.mul(uv7.pow22523());

        // Check v * x^2 == u or -u.
        let vx2 = v.mul(x.sq());
        if !vx2.eq_ct(u) {
            if vx2.eq_ct(u.neg()) {
                x = x.mul(Fe25519::SQRT_M1);
            } else {
                return None;
            }
        }

        // Strict RFC 8032 §5.1.3: x == 0 with sign bit 1 is invalid.
        if x.is_zero() && sign == 1 {
            return None;
        }
        if x.is_negative() != sign {
            x = x.neg();
        }

        Some(Self {
            x,
            y,
            z: Fe25519::ONE,
            t: x.mul(y),
        })
    }

    /// Returns `true` iff `8 * self == O` (point lies in the small-order cofactor-8 subgroup).
    fn is_small_order(self) -> bool {
        let p8 = self.double().double().double();
        // Projective identity has X == 0 and Y == Z (nonzero).
        p8.x.is_zero() && p8.y.eq_ct(p8.z)
    }

    fn eq_projective(self, other: Self) -> bool {
        self.x.mul(other.z).eq_ct(other.x.mul(self.z))
            && self.y.mul(other.z).eq_ct(other.y.mul(self.z))
    }
}

/// Group order `L = 2^252 + 27742317777372353535851937790883648493` in 64-bit LE limbs.
const L_LIMBS: [u64; 5] = [
    0x5812_631a_5cf5_d3ed,
    0x14de_f9de_a2f7_9cd6,
    0x0000_0000_0000_0000,
    0x1000_0000_0000_0000,
    0,
];

/// Returns `true` iff the 32-byte little-endian scalar is strictly `< L`.
fn scalar_is_canonical(s: &[u8; 32]) -> bool {
    let limbs = [
        u64::from_le_bytes(s[0..8].try_into().unwrap()),
        u64::from_le_bytes(s[8..16].try_into().unwrap()),
        u64::from_le_bytes(s[16..24].try_into().unwrap()),
        u64::from_le_bytes(s[24..32].try_into().unwrap()),
    ];
    for i in (0..4).rev() {
        if limbs[i] < L_LIMBS[i] {
            return true;
        }
        if limbs[i] > L_LIMBS[i] {
            return false;
        }
    }
    false
}

/// Constant-time reduction of a 512-bit little-endian integer modulo `L`.
fn reduce_mod_l(bytes: &[u8; 64]) -> [u8; 32] {
    let mut rem = [0u64; 5];
    for bit_idx in (0..512).rev() {
        let byte = bytes[bit_idx / 8];
        let bit = ((byte >> (bit_idx % 8)) & 1) as u64;

        // rem = (rem << 1) | bit
        let mut carry = bit;
        for limb in &mut rem {
            let next_carry = *limb >> 63;
            *limb = (*limb << 1) | carry;
            carry = next_carry;
        }

        // diff = rem - L_LIMBS
        let mut diff = [0u64; 5];
        let mut borrow = 0u64;
        for i in 0..5 {
            let (d1, b1) = rem[i].overflowing_sub(L_LIMBS[i]);
            let (d2, b2) = d1.overflowing_sub(borrow);
            diff[i] = d2;
            borrow = (b1 as u64) | (b2 as u64);
        }

        // Constant-time select: keep diff when borrow == 0 (rem >= L).
        let take_diff = 0u64.wrapping_sub(1 - borrow);
        for i in 0..5 {
            rem[i] = (diff[i] & take_diff) | (rem[i] & !take_diff);
        }
    }

    let mut out = [0u8; 32];
    for i in 0..4 {
        out[i * 8..(i + 1) * 8].copy_from_slice(&rem[i].to_le_bytes());
    }
    out
}

/// Compute `(a * b + c) mod L` for 256-bit little-endian scalars.
fn scalar_mul_add_mod_l(a: &[u8; 32], b: &[u8; 32], c: &[u8; 32]) -> [u8; 32] {
    let al = [
        u64::from_le_bytes(a[0..8].try_into().unwrap()) as u128,
        u64::from_le_bytes(a[8..16].try_into().unwrap()) as u128,
        u64::from_le_bytes(a[16..24].try_into().unwrap()) as u128,
        u64::from_le_bytes(a[24..32].try_into().unwrap()) as u128,
    ];
    let bl = [
        u64::from_le_bytes(b[0..8].try_into().unwrap()) as u128,
        u64::from_le_bytes(b[8..16].try_into().unwrap()) as u128,
        u64::from_le_bytes(b[16..24].try_into().unwrap()) as u128,
        u64::from_le_bytes(b[24..32].try_into().unwrap()) as u128,
    ];
    let cl = [
        u64::from_le_bytes(c[0..8].try_into().unwrap()) as u128,
        u64::from_le_bytes(c[8..16].try_into().unwrap()) as u128,
        u64::from_le_bytes(c[16..24].try_into().unwrap()) as u128,
        u64::from_le_bytes(c[24..32].try_into().unwrap()) as u128,
    ];

    let mut acc = [0u128; 8];
    acc[..4].copy_from_slice(&cl);
    for i in 0..4 {
        let mut carry = 0u128;
        for j in 0..4 {
            let sum = acc[i + j] + al[i] * bl[j] + carry;
            acc[i + j] = sum & 0xffff_ffff_ffff_ffff;
            carry = sum >> 64;
        }
        let mut k = i + 4;
        while carry > 0 && k < 8 {
            let sum = acc[k] + carry;
            acc[k] = sum & 0xffff_ffff_ffff_ffff;
            carry = sum >> 64;
            k += 1;
        }
    }

    let mut prod = [0u8; 64];
    for i in 0..8 {
        prod[i * 8..(i + 1) * 8].copy_from_slice(&(acc[i] as u64).to_le_bytes());
    }
    reduce_mod_l(&prod)
}

/// Derive the 32-byte compressed RFC 8032 Ed25519 public key from a 32-byte seed.
pub(crate) fn public_key_from_seed(seed: &[u8; 32]) -> [u8; 32] {
    let h = Sha512::digest(seed);
    let mut a = [0u8; 32];
    a.copy_from_slice(&h[0..32]);
    a[0] &= 248;
    a[31] &= 127;
    a[31] |= 64;
    ExtPoint::BASEPOINT.scalar_mul(&a).compress()
}

/// Produce a deterministic RFC 8032 pure Ed25519 64-byte signature over `message`.
pub(crate) fn sign(seed: &[u8; 32], message: &[u8]) -> [u8; 64] {
    let h = Sha512::digest(seed);
    let mut a = [0u8; 32];
    a.copy_from_slice(&h[0..32]);
    a[0] &= 248;
    a[31] &= 127;
    a[31] |= 64;

    let pk = ExtPoint::BASEPOINT.scalar_mul(&a).compress();

    let mut rh = Sha512::new();
    rh.update(&h[32..64]);
    rh.update(message);
    let r = reduce_mod_l(&rh.finalize());
    let r_enc = ExtPoint::BASEPOINT.scalar_mul(&r).compress();

    let mut kh = Sha512::new();
    kh.update(&r_enc);
    kh.update(&pk);
    kh.update(message);
    let k = reduce_mod_l(&kh.finalize());

    let s = scalar_mul_add_mod_l(&k, &a, &r);
    let mut sig = [0u8; 64];
    sig[0..32].copy_from_slice(&r_enc);
    sig[32..64].copy_from_slice(&s);
    sig
}

/// Strict RFC 8032 / Wycheproof verification of an Ed25519 signature.
pub(crate) fn verify_strict(public_key: &[u8; 32], message: &[u8], signature: &[u8; 64]) -> bool {
    let mut r_bytes = [0u8; 32];
    let mut s_bytes = [0u8; 32];
    r_bytes.copy_from_slice(&signature[0..32]);
    s_bytes.copy_from_slice(&signature[32..64]);

    if !scalar_is_canonical(&s_bytes) {
        return false;
    }
    let Some(a_pt) = ExtPoint::decompress_strict(public_key) else {
        return false;
    };
    if a_pt.is_small_order() {
        return false;
    }
    let Some(r_pt) = ExtPoint::decompress_strict(&r_bytes) else {
        return false;
    };
    if r_pt.is_small_order() {
        return false;
    }

    let mut kh = Sha512::new();
    kh.update(&r_bytes);
    kh.update(public_key);
    kh.update(message);
    let k = reduce_mod_l(&kh.finalize());

    let lhs = ExtPoint::BASEPOINT.scalar_mul(&s_bytes);
    let rhs = r_pt.add(a_pt.scalar_mul(&k));
    lhs.eq_projective(rhs)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn from_hex<const N: usize>(s: &str) -> [u8; N] {
        assert_eq!(s.len(), N * 2);
        let mut out = [0u8; N];
        for i in 0..N {
            out[i] = u8::from_str_radix(&s[i * 2..i * 2 + 2], 16).unwrap();
        }
        out
    }

    fn from_hex_vec(s: &str) -> Vec<u8> {
        (0..s.len() / 2)
            .map(|i| u8::from_str_radix(&s[i * 2..i * 2 + 2], 16).unwrap())
            .collect()
    }

    #[test]
    fn rfc_8032_section_7_1_vectors_1_2_3_exact() {
        let cases = [
            (
                "9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60",
                "d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a",
                "",
                "e5564300c360ac729086e2cc806e828a84877f1eb8e5d974d873e065224901555fb8821590a33bacc61e39701cf9b46bd25bf5f0595bbe24655141438e7a100b",
            ),
            (
                "4ccd089b28ff96da9db6c346ec114e0f5b8a319f35aba624da8cf6ed4fb8a6fb",
                "3d4017c3e843895a92b70aa74d1b7ebc9c982ccf2ec4968cc0cd55f12af4660c",
                "72",
                "92a009a9f0d4cab8720e820b5f642540a2b27b5416503f8fb3762223ebdb69da085ac1e43e15996e458f3613d0f11d8c387b2eaeb4302aeeb00d291612bb0c00",
            ),
            (
                "c5aa8df43f9f837bedb7442f31dcb7b166d38535076f094b85ce3a2e0b4458f7",
                "fc51cd8e6218a1a38da47ed00230f0580816ed13ba3303ac5deb911548908025",
                "af82",
                "6291d657deec24024827e69c3abe01a30ce548a284743a445e3680d7db5ac3ac18ff9b538d16f290ae67f760984dc6594a7c15e9716ed28dc027beceea1ec40a",
            ),
        ];

        for (sk_hex, pk_hex, msg_hex, sig_hex) in cases {
            let sk: [u8; 32] = from_hex(sk_hex);
            let expected_pk: [u8; 32] = from_hex(pk_hex);
            let expected_sig: [u8; 64] = from_hex(sig_hex);
            let msg = from_hex_vec(msg_hex);

            assert_eq!(public_key_from_seed(&sk), expected_pk);
            let sig = sign(&sk, &msg);
            assert_eq!(sig, expected_sig);
            assert!(verify_strict(&expected_pk, &msg, &sig));

            // Flipping 1 bit in message, pubkey, or signature MUST fail!
            let mut bad_sig = sig;
            bad_sig[0] ^= 1;
            assert!(!verify_strict(&expected_pk, &msg, &bad_sig));
            let mut bad_msg = msg.clone();
            bad_msg.push(0);
            assert!(!verify_strict(&expected_pk, &bad_msg, &sig));
        }
    }

    #[test]
    fn wycheproof_malleability_non_canonical_and_small_order_rejected() {
        let sk: [u8; 32] =
            from_hex("9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60");
        let pk = public_key_from_seed(&sk);
        let sig = sign(&sk, b"franken_lean checkpoint");
        assert!(verify_strict(&pk, b"franken_lean checkpoint", &sig));

        // 1. Malleated S' = S + L (non-canonical S >= L) MUST be rejected!
        let mut malleated = sig;
        let mut carry = 0u16;
        let l_bytes: [u8; 32] = [
            237, 211, 245, 92, 26, 99, 18, 88, 214, 156, 247, 162, 222, 249, 222, 20, 0, 0, 0, 0,
            0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16,
        ];
        for i in 0..32 {
            let sum = (malleated[32 + i] as u16) + (l_bytes[i] as u16) + carry;
            malleated[32 + i] = (sum & 0xff) as u8;
            carry = sum >> 8;
        }
        assert!(!verify_strict(&pk, b"franken_lean checkpoint", &malleated));

        // 2. Small-order public key (identity point y=1, sign=0) MUST be rejected!
        let mut identity_pk = [0u8; 32];
        identity_pk[0] = 1;
        let mut forged = [0u8; 64];
        forged[0] = 1; // R = identity, S = 0
        assert!(!verify_strict(&identity_pk, b"anything", &forged));

        // 3. Non-canonical y >= p (`0xedff..ff7f`) MUST be rejected!
        let mut non_canon_pk = [0xffu8; 32];
        non_canon_pk[0] = 0xed;
        non_canon_pk[31] = 0x7f;
        assert!(ExtPoint::decompress_strict(&non_canon_pk).is_none());
        assert!(!verify_strict(&non_canon_pk, b"msg", &sig));

        // 4. Non-canonical x == 0 with sign bit 1 (`y=1, sign=1`) MUST be rejected!
        let mut bad_zero_x = [0u8; 32];
        bad_zero_x[0] = 1;
        bad_zero_x[31] = 0x80;
        assert!(ExtPoint::decompress_strict(&bad_zero_x).is_none());
    }
}
