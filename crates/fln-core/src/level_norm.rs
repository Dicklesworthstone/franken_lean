//! Canonical Algebraic Universe-Level Semiring Normalizer
//! (Family 07: Algebraic Normalization; plan §8, §10; bead `fln-rc1218-bridge-program-gtxv.55`).
//!
//! Pure `#![forbid(unsafe_code)]` Rust. Reduces arbitrary Lean 4 universe [`Level`]
//! expressions into a unique, confluent `(max, imax, +k)` semiring normal form so
//! syntactically distinct but algebraically identical levels (e.g.
//! `max (max u 2) (max v (u + 1))` vs `max v (max 2 (u + 1))`) collapse to ONE
//! canonical [`Level`] for Synod SLG tabling, K2 Glued-NbE, and hash-consed arenas.
//!
//! ## Soundness Law
//! For every valuation `rho : Param ∪ MVar -> ℕ`:
//! `eval(normalize_level(l), rho) == eval(l, rho)`
//! and idempotence:
//! `normalize_level(normalize_level(l)) == normalize_level(l)`.

use std::collections::BTreeMap;

use crate::level::{LMVarId, Level, LevelTooDeep, LevelView};
use crate::name::Name;

/// Explicit FL-INV-07 budgets for algebraic level normalization.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct LevelNormBudget {
    pub max_nodes: usize,
    pub max_terms: usize,
}

impl Default for LevelNormBudget {
    fn default() -> Self {
        Self {
            max_nodes: 65_536,
            max_terms: 4_096,
        }
    }
}

/// Typed failure when level normalization exceeds depth or node budgets (FL-INV-07).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LevelNormError {
    BudgetExhausted {
        resource: &'static str,
        limit: usize,
        observed: usize,
    },
    LevelTooDeep(LevelTooDeep),
}

impl From<LevelTooDeep> for LevelNormError {
    fn from(e: LevelTooDeep) -> Self {
        Self::LevelTooDeep(e)
    }
}

/// Canonical atomic base inside a max-semiring sum `max(c, base_1 + k_1, ...)`.
/// Every atomic base represents a non-negative integer expression whose value
/// under any assignment `rho` is `>= 0`.
#[derive(Debug, Clone, PartialEq, Eq)]
enum Atom {
    /// Universe parameter `u`.
    Param(String, Name),
    /// Universe metavariable `?u`.
    MVar(String, LMVarId),
    /// Irreducible `imax(u, v)` where `v` is NOT statically `0` and NOT statically `>= 1`
    /// (i.e. `v` has constant floor `0` and depends on an atomic parameter/mvar/imax).
    IMax(Box<NormLevel>, Box<NormLevel>),
}

impl Ord for Atom {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        use std::cmp::Ordering;
        match (self, other) {
            (Self::Param(a, _), Self::Param(b, _)) => a.cmp(b),
            (Self::Param(_, _), _) => Ordering::Less,
            (_, Self::Param(_, _)) => Ordering::Greater,
            (Self::MVar(a, _), Self::MVar(b, _)) => a.cmp(b),
            (Self::MVar(_, _), Self::IMax(_, _)) => Ordering::Less,
            (Self::IMax(_, _), Self::MVar(_, _)) => Ordering::Greater,
            (Self::IMax(u1, v1), Self::IMax(u2, v2)) => u1.cmp(u2).then_with(|| v1.cmp(v2)),
        }
    }
}

impl PartialOrd for Atom {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

/// Canonical max-semiring normal form:
/// `max(const_offset, atom_1 + off_1, atom_2 + off_2, ...)`
///
/// Invariants:
/// - `atoms` is a canonically sorted `BTreeMap<Atom, u32>` with deduplicated keys
///   (implementing associativity, commutativity, idempotence, and `u+k1 ⊔ u+k2 = u+max(k1,k2)`).
/// - If any atom has offset `k >= const_offset`, then `const_offset` is absorbed to `0`
///   (since every `Atom >= 0` implies `Atom + k >= k >= const_offset`).
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
struct NormLevel {
    const_offset: u32,
    atoms: BTreeMap<Atom, u32>,
}

impl NormLevel {
    fn constant(k: u32) -> Self {
        Self {
            const_offset: k,
            atoms: BTreeMap::new(),
        }
    }

    fn atom(a: Atom) -> Self {
        let mut atoms = BTreeMap::new();
        atoms.insert(a, 0);
        Self {
            const_offset: 0,
            atoms,
        }
    }

    fn is_zero(&self) -> bool {
        self.const_offset == 0 && self.atoms.is_empty()
    }

    /// True iff `eval(self, rho) >= 1` for EVERY valuation `rho`.
    fn is_strictly_positive(&self) -> bool {
        self.const_offset >= 1 || self.atoms.values().any(|&k| k >= 1)
    }

    /// Distribute `+1` (`succ`) across every summand in the max-semiring:
    /// `succ(max(c, a_i + k_i)) = max(c + 1, a_i + (k_i + 1))`.
    fn add_const(mut self, delta: u32) -> Self {
        if delta == 0 {
            return self;
        }
        if self.atoms.is_empty() {
            self.const_offset = self.const_offset.saturating_add(delta);
            return self;
        }
        if self.const_offset > 0 {
            self.const_offset = self.const_offset.saturating_add(delta);
        } else {
            // Even if const_offset was absorbed to 0 because some atom had k >= 0,
            // every atom is bumped by delta so the floor is at least delta.
            self.const_offset = delta;
        }
        for k in self.atoms.values_mut() {
            *k = k.saturating_add(delta);
        }
        self.absorb_const();
        self
    }

    fn absorb_const(&mut self) {
        if self.atoms.values().any(|&k| k >= self.const_offset) {
            self.const_offset = 0;
        }
    }

    fn max_with(mut self, other: Self, budget: LevelNormBudget) -> Result<Self, LevelNormError> {
        self.const_offset = self.const_offset.max(other.const_offset);
        for (atom, k) in other.atoms {
            self.atoms
                .entry(atom)
                .and_modify(|cur| *cur = (*cur).max(k))
                .or_insert(k);
        }
        if self.atoms.len() > budget.max_terms {
            return Err(LevelNormError::BudgetExhausted {
                resource: "max_terms",
                limit: budget.max_terms,
                observed: self.atoms.len(),
            });
        }
        self.absorb_const();
        Ok(self)
    }

    /// Semiring `imax(u, v)` rules:
    /// - `imax(u, 0) = 0`
    /// - `imax(u, v) = max(u, v)` whenever `v` is guaranteed `>= 1`
    /// - `imax(0, v) = v`
    /// - `imax(u, u) = u`
    /// - `imax(u, max(v_1, v_2)) = max(imax(u, v_1), imax(u, v_2))` (right distributivity!)
    /// - `imax(u, imax(v, w))` when `u == v` -> `imax(u, w)` (idempotent absorption!)
    fn imax_with(self, rhs: Self, budget: LevelNormBudget) -> Result<Self, LevelNormError> {
        if rhs.is_zero() {
            return Ok(Self::constant(0));
        }
        if rhs.is_strictly_positive() {
            return self.max_with(rhs, budget);
        }
        if self.is_zero() {
            return Ok(rhs);
        }
        if self == rhs {
            return Ok(self);
        }
        // Right distributivity of `imax` over `max`:
        // `imax(u, max(a_1, a_2, ...)) = max_i imax(u, a_i)`.
        // Since `!rhs.is_strictly_positive()`, `rhs.const_offset == 0` and every atom in
        // `rhs.atoms` has offset `0`!
        if rhs.atoms.len() > 1 {
            let mut acc = Self::constant(0);
            for (atom, _zero_off) in rhs.atoms {
                let piece = self.clone().imax_with(Self::atom(atom), budget)?;
                acc = acc.max_with(piece, budget)?;
            }
            return Ok(acc);
        }

        // Now `rhs` is a single atom with offset 0 (e.g. `v` or `imax(w, z)`).
        // If `self` is a `max` that already contains `rhs` with offset 0 and nothing else
        // smaller? Note `imax(max(a, b), v)` does NOT always simplify unless `a == v` or `b == v`,
        // where `imax(max(u, v), v) = max(imax(u, v), v)` — wait: if `v == 0`, LHS is 0, while
        // `max(imax(u, 0), 0) = 0`; if `v > 0`, LHS is `max(u, v)` and RHS is `max(max(u, v), v) = max(u, v)`!
        // And `imax(u, imax(u, w))`: if `w == 0`, both are 0; if `w > 0`, `imax(u, w) >= w >= 1`,
        // so `imax(u, imax(u, w)) = max(u, max(u, w)) = max(u, w) = imax(u, w)`!
        let (rhs_atom, _) = rhs.atoms.into_iter().next().expect("non-empty rhs");
        if let Atom::IMax(ref inner_u, ref inner_w) = rhs_atom
            && **inner_u == self
        {
            return Ok(Self::atom(Atom::IMax(inner_u.clone(), inner_w.clone())));
        }

        Ok(Self::atom(Atom::IMax(
            Box::new(self),
            Box::new(Self::atom(rhs_atom)),
        )))
    }

    fn to_level(&self) -> Result<Level, LevelTooDeep> {
        let mut terms: Vec<Level> = Vec::with_capacity(self.atoms.len() + 1);
        for (atom, &offset) in &self.atoms {
            let mut base = match atom {
                Atom::Param(_, n) => Level::param(n.clone()),
                Atom::MVar(_, id) => Level::mvar(id.clone()),
                Atom::IMax(u, v) => Level::imax(u.to_level()?, v.to_level()?)?,
            };
            for _ in 0..offset {
                base = base.succ()?;
            }
            terms.push(base);
        }
        if self.const_offset > 0 || terms.is_empty() {
            let mut c = Level::zero();
            for _ in 0..self.const_offset {
                c = c.succ()?;
            }
            terms.push(c);
        }

        // Right-associate `max(t_0, max(t_1, ...))` deterministically.
        let mut iter = terms.into_iter().rev();
        let mut acc = iter.next().expect("at least one term");
        for t in iter {
            acc = Level::max(t, acc)?;
        }
        Ok(acc)
    }
}

fn normalize_rec(
    level: &Level,
    budget: LevelNormBudget,
    visited: &mut usize,
) -> Result<NormLevel, LevelNormError> {
    *visited += 1;
    if *visited > budget.max_nodes {
        return Err(LevelNormError::BudgetExhausted {
            resource: "max_nodes",
            limit: budget.max_nodes,
            observed: *visited,
        });
    }
    match level.view() {
        LevelView::Zero => Ok(NormLevel::constant(0)),
        LevelView::Succ(u) => {
            // Collapse contiguous succ chains iteratively to avoid deep recursion on large constants.
            let mut delta: u32 = 1;
            let mut cur = u;
            while let LevelView::Succ(inner) = cur.view() {
                delta = delta.saturating_add(1);
                cur = inner;
            }
            Ok(normalize_rec(cur, budget, visited)?.add_const(delta))
        }
        LevelView::Max(u, v) => {
            let nu = normalize_rec(u, budget, visited)?;
            let nv = normalize_rec(v, budget, visited)?;
            nu.max_with(nv, budget)
        }
        LevelView::IMax(u, v) => {
            let nu = normalize_rec(u, budget, visited)?;
            let nv = normalize_rec(v, budget, visited)?;
            nu.imax_with(nv, budget)
        }
        LevelView::Param(n) => Ok(NormLevel::atom(Atom::Param(
            n.to_display_string(),
            n.clone(),
        ))),
        LevelView::MVar(id) => Ok(NormLevel::atom(Atom::MVar(
            id.0.to_display_string(),
            id.clone(),
        ))),
    }
}

/// Normalize a universe [`Level`] into its canonical semiring normal form.
pub fn normalize_level(level: &Level, budget: LevelNormBudget) -> Result<Level, LevelNormError> {
    let mut visited = 0usize;
    let norm = normalize_rec(level, budget, &mut visited)?;
    Ok(norm.to_level()?)
}

/// True iff two universe [`Level`]s normalize to the exact same canonical
/// algebraic normal form under `budget`.
pub fn levels_semiring_equivalent(
    lhs: &Level,
    rhs: &Level,
    budget: LevelNormBudget,
) -> Result<bool, LevelNormError> {
    Ok(normalize_level(lhs, budget)? == normalize_level(rhs, budget)?)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn p(name: &str) -> Level {
        Level::param(Name::str(Name::anonymous(), name))
    }

    fn k(n: u32) -> Level {
        let mut l = Level::zero();
        for _ in 0..n {
            l = l.succ().unwrap();
        }
        l
    }

    fn eval_level(l: &Level, env: &BTreeMap<String, u32>) -> u32 {
        match l.view() {
            LevelView::Zero => 0,
            LevelView::Succ(u) => eval_level(u, env) + 1,
            LevelView::Max(u, v) => eval_level(u, env).max(eval_level(v, env)),
            LevelView::IMax(u, v) => {
                let ev = eval_level(v, env);
                if ev == 0 {
                    0
                } else {
                    eval_level(u, env).max(ev)
                }
            }
            LevelView::Param(n) => *env.get(&n.to_display_string()).unwrap_or(&0),
            LevelView::MVar(id) => *env.get(&id.0.to_display_string()).unwrap_or(&0),
        }
    }

    #[test]
    fn canonical_semiring_laws_and_confluence() {
        let u = p("u");
        let v = p("v");
        let w = p("w");
        let b = LevelNormBudget::default();

        // Commutativity + associativity + idempotence + absorption:
        // max(max(u, 2), max(v, u+1)) == max(v, max(2, u+1))
        let lhs = Level::max(
            Level::max(u.clone(), k(2)).unwrap(),
            Level::max(v.clone(), u.clone().succ().unwrap()).unwrap(),
        )
        .unwrap();
        let rhs = Level::max(
            v.clone(),
            Level::max(k(2), u.clone().succ().unwrap()).unwrap(),
        )
        .unwrap();
        assert!(levels_semiring_equivalent(&lhs, &rhs, b).unwrap());

        // Constant absorption: max(u + 3, 2) == u + 3
        let absorbed = Level::max(
            u.clone().succ().unwrap().succ().unwrap().succ().unwrap(),
            k(2),
        )
        .unwrap();
        let u3 = u.clone().succ().unwrap().succ().unwrap().succ().unwrap();
        assert_eq!(normalize_level(&absorbed, b).unwrap(), u3);

        // imax rules:
        // imax(u, 0) = 0
        assert_eq!(
            normalize_level(&Level::imax(u.clone(), k(0)).unwrap(), b).unwrap(),
            k(0)
        );
        // imax(u, succ v) = max(u, succ v)
        let im_pos = Level::imax(u.clone(), v.clone().succ().unwrap()).unwrap();
        let mx_pos = Level::max(u.clone(), v.clone().succ().unwrap()).unwrap();
        assert!(levels_semiring_equivalent(&im_pos, &mx_pos, b).unwrap());

        // Right distributivity of imax over max:
        // imax(u, max(v, w)) == max(imax(u, v), imax(u, w))
        let im_dist_l = Level::imax(u.clone(), Level::max(v.clone(), w.clone()).unwrap()).unwrap();
        let im_dist_r = Level::max(
            Level::imax(u.clone(), v.clone()).unwrap(),
            Level::imax(u.clone(), w.clone()).unwrap(),
        )
        .unwrap();
        assert!(levels_semiring_equivalent(&im_dist_l, &im_dist_r, b).unwrap());

        // Idempotence: norm(norm(x)) == norm(x)
        let n1 = normalize_level(&im_dist_l, b).unwrap();
        let n2 = normalize_level(&n1, b).unwrap();
        assert_eq!(n1, n2);
    }

    #[test]
    fn exhaustive_valuation_soundness_across_300_random_level_terms() {
        let mut rng: u64 = 0x1337_5eaf_9988_7766;
        let mut next = || {
            rng ^= rng << 13;
            rng ^= rng >> 7;
            rng ^= rng << 17;
            rng
        };

        let params = [p("u"), p("v"), p("w")];
        let b = LevelNormBudget::default();

        for _ in 0..300 {
            let mut pool = vec![
                k(0),
                k(1),
                k(2),
                params[0].clone(),
                params[1].clone(),
                params[2].clone(),
            ];
            for _ in 0..10 {
                let op = next() % 4;
                let a = pool[(next() as usize) % pool.len()].clone();
                let b_term = pool[(next() as usize) % pool.len()].clone();
                let expr = match op {
                    0 => a.succ().unwrap(),
                    1 => Level::max(a, b_term).unwrap(),
                    2 => Level::imax(a, b_term).unwrap(),
                    _ => Level::max(b_term, a).unwrap(),
                };
                pool.push(expr);
            }
            let term = pool.last().unwrap();
            let norm = normalize_level(term, b).unwrap();
            let norm2 = normalize_level(&norm, b).unwrap();
            assert_eq!(norm, norm2, "normalization must be idempotent");

            // Check exact semantic equality over all 4^3 = 64 valuations {0,1,2,3}^3!
            let mut env = BTreeMap::new();
            for vu in 0..4u32 {
                env.insert("u".to_owned(), vu);
                for vv in 0..4u32 {
                    env.insert("v".to_owned(), vv);
                    for vw in 0..4u32 {
                        env.insert("w".to_owned(), vw);
                        assert_eq!(
                            eval_level(term, &env),
                            eval_level(&norm, &env),
                            "soundness violation at u={vu}, v={vv}, w={vw}"
                        );
                    }
                }
            }
        }
    }
}
