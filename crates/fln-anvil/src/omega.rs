//! Native integer linear arithmetic with replayable contradiction certificates.
//!
//! Fourier–Motzkin elimination combines upper bounds with positive integer
//! multipliers. Gcd division with floor rounding tightens every derived bound.
//! Selection prefers one-sided elimination, then a side with unit coefficients,
//! then fewer generated pairs, with original variable ordinals breaking ties.
//!
//! The explicit integer-search entry point extends failed reconstruction with
//! exact rational reconstruction and bounded integer case splitting. Each
//! contradiction leaf retains its linear certificate and exact assumptions.
//! The default entry points preserve the pinned elimination coverage; extended
//! search is a frontier capability, not full Presburger coverage. Every
//! `Sat` witness satisfies the original input; every `Unsat` remains untrusted
//! data for the elaborator's ordinary kernel-checked proof replay. No external
//! solver, upstream execution, global state or machine-width numeric bound is used.

use fln_bignum::{int::BigInt, nat::BigNat};
pub use fln_elab::arithmetic::{
    LinearConstraint, OMEGA_BRANCH_CERTIFICATE_VERSION, OMEGA_CERTIFICATE_VERSION,
    OmegaBranchCertificate, OmegaBranchNode, OmegaCertificate, OmegaInconclusive, OmegaLimits,
    OmegaOutcome, OmegaResource, OmegaStep,
};
use std::collections::BTreeMap;

mod branch;
pub use branch::{check_branch_certificate, decode_branch_certificate, encode_branch_certificate};
mod certificate;
pub use certificate::{
    CertificateError, check_certificate, decode_certificate, encode_certificate,
};

type Attempt<T> = Result<T, OmegaInconclusive>;

struct Meter<'a> {
    limits: OmegaLimits,
    used: u64,
    // Conservatively charge retained candidate/certificate storage, including
    // discarded candidates, so allocation churn cannot escape the storage cap.
    bytes: usize,
    cancelled: &'a mut dyn FnMut() -> bool,
}

impl Meter<'_> {
    fn limit(resource: OmegaResource, limit: usize, observed: usize) -> OmegaInconclusive {
        OmegaInconclusive::ResourceLimit {
            resource,
            limit: u64::try_from(limit).unwrap_or(u64::MAX),
            observed: u64::try_from(observed).unwrap_or(u64::MAX),
        }
    }

    fn tick(&mut self, amount: u64) -> Attempt<()> {
        if (self.cancelled)() {
            return Err(OmegaInconclusive::Cancelled);
        }
        let next = self.used.saturating_add(amount);
        if next > self.limits.max_steps || amount > u64::MAX - self.used {
            return Err(OmegaInconclusive::ResourceLimit {
                resource: OmegaResource::Steps,
                limit: self.limits.max_steps,
                observed: next,
            });
        }
        self.used = next;
        Ok(())
    }

    fn width(&mut self, limbs: usize) -> Attempt<()> {
        self.tick(1)?;
        if limbs > self.limits.max_coefficient_limbs {
            return Err(Self::limit(
                OmegaResource::CoefficientLimbs,
                self.limits.max_coefficient_limbs,
                limbs,
            ));
        }
        Ok(())
    }

    fn integer(&mut self, n: &BigInt) -> Attempt<()> {
        self.width(n.magnitude().limbs_le().len())
    }

    fn storage(&mut self, bytes: usize) -> Attempt<()> {
        self.tick(1)?;
        let next = self.bytes.saturating_add(bytes);
        if next > self.limits.max_certificate_bytes || bytes > usize::MAX - self.bytes {
            return Err(Self::limit(
                OmegaResource::CertificateBytes,
                self.limits.max_certificate_bytes,
                next,
            ));
        }
        self.bytes = next;
        Ok(())
    }

    fn reserve<T>(&mut self, values: &mut Vec<T>, additional: usize) -> Attempt<()> {
        self.storage(additional.saturating_mul(std::mem::size_of::<T>()))?;
        values.try_reserve(additional).map_err(|_| {
            Self::limit(
                OmegaResource::Allocation,
                values.capacity(),
                values.len().saturating_add(additional),
            )
        })
    }

    fn copy_nat(&mut self, n: &BigNat) -> Attempt<BigNat> {
        let limbs = n.limbs_le().len();
        self.width(limbs)?;
        self.tick(limbs as u64)?;
        self.storage(limbs.saturating_mul(8))?;
        Ok(n.clone())
    }

    fn copy_int(&mut self, n: &BigInt) -> Attempt<BigInt> {
        let limbs = n.magnitude().limbs_le().len();
        self.width(limbs)?;
        self.tick(limbs as u64)?;
        self.storage(limbs.saturating_mul(8))?;
        Ok(n.clone())
    }

    fn add(&mut self, a: &BigInt, b: &BigInt) -> Attempt<BigInt> {
        let width = a
            .magnitude()
            .limbs_le()
            .len()
            .max(b.magnitude().limbs_le().len());
        self.width(width)?;
        self.tick(width as u64 + 1)?;
        let result = a.add(b);
        self.integer(&result)?;
        Ok(result)
    }

    fn sub(&mut self, a: &BigInt, b: &BigInt) -> Attempt<BigInt> {
        let width = a
            .magnitude()
            .limbs_le()
            .len()
            .max(b.magnitude().limbs_le().len());
        self.width(width)?;
        self.tick(width as u64 + 1)?;
        let result = a.sub(b);
        self.integer(&result)?;
        Ok(result)
    }

    fn mul(&mut self, a: &BigInt, b: &BigInt) -> Attempt<BigInt> {
        if a.is_zero() || b.is_zero() {
            self.tick(1)?;
            return Ok(BigInt::zero());
        }
        let aw = a.magnitude().limbs_le().len();
        let bw = b.magnitude().limbs_le().len();
        // At most one extra limb is allocated temporarily; the normalized
        // result must meet the configured width before it can be retained.
        self.width(aw.saturating_add(bw).saturating_sub(1))?;
        self.tick((aw as u64).saturating_mul(bw as u64).saturating_add(1))?;
        let result = a.mul(b);
        self.integer(&result)?;
        Ok(result)
    }

    fn div(&mut self, a: &BigInt, b: &BigInt) -> Attempt<BigInt> {
        if a.is_zero() {
            self.tick(1)?;
            return Ok(BigInt::zero());
        }
        let aw = a.magnitude().limbs_le().len();
        let bw = b.magnitude().limbs_le().len();
        self.width(aw.max(bw))?;
        if b.magnitude() == &BigNat::from_u64(1) {
            self.tick(aw as u64 + 1)?;
            return Ok(if b.is_negative() {
                BigInt::from_sign_magnitude(!a.is_negative(), a.magnitude().clone())
            } else {
                a.clone()
            });
        }
        if let ([al], [bl]) = (a.magnitude().limbs_le(), b.magnitude().limbs_le()) {
            // Single-limb machine-word Euclidean division (exact match to
            // `BigInt::ediv`, avoiding multi-limb allocation). Since `bl >= 2`,
            // `al / bl + 1` cannot overflow `u64`.
            self.tick(4)?;
            let a_neg = a.is_negative();
            let b_neg = b.is_negative();
            let q = al / bl;
            let rem = al % bl;
            let (q_neg, q_mag) = if a_neg && rem != 0 {
                (!b_neg, q + 1)
            } else {
                (a_neg != b_neg && q != 0, q)
            };
            return Ok(BigInt::from_sign_magnitude(
                q_neg && q_mag != 0,
                BigNat::from_u64(q_mag),
            ));
        }
        self.tick(
            (aw as u64 + 1)
                .saturating_mul(bw as u64 + 1)
                .saturating_mul(64),
        )?;
        Ok(a.ediv(b))
    }

    fn gcd(&mut self, a: &BigNat, b: &BigNat) -> Attempt<BigNat> {
        let width = a.limbs_le().len().max(b.limbs_le().len());
        self.width(width)?;
        if a.is_zero() {
            self.tick(1)?;
            return Ok(b.clone());
        }
        if b.is_zero() {
            self.tick(1)?;
            return Ok(a.clone());
        }
        if let (&[mut x], &[mut y]) = (a.limbs_le(), b.limbs_le()) {
            let mut steps = 1u64;
            while y != 0 {
                let r = x % y;
                x = y;
                y = r;
                steps += 1;
            }
            self.tick(steps)?;
            return Ok(BigNat::from_u64(x));
        }
        self.tick((width as u64 + 1).saturating_pow(2).saturating_mul(128))?;
        Ok(a.gcd(b))
    }

    fn dimensions(&mut self, inputs: &[LinearConstraint]) -> Attempt<usize> {
        self.tick(1)?;
        let row_limit = self.limits.max_rows.min(u32::MAX as usize);
        if inputs.len() > row_limit {
            return Err(Self::limit(OmegaResource::Rows, row_limit, inputs.len()));
        }
        let mut dimensions = 0;
        for row in inputs {
            self.tick(1)?;
            dimensions = dimensions.max(row.coeffs.len());
            let variable_limit = self.limits.max_variables.min(u32::MAX as usize);
            if dimensions > variable_limit {
                return Err(Self::limit(
                    OmegaResource::Variables,
                    variable_limit,
                    dimensions,
                ));
            }
            self.integer(&row.bound)?;
            for coefficient in &row.coeffs {
                self.integer(coefficient)?;
            }
        }
        Ok(dimensions)
    }

    fn copy_row(&mut self, row: &LinearConstraint, dimensions: usize) -> Attempt<LinearConstraint> {
        let mut coeffs = Vec::new();
        self.reserve(&mut coeffs, dimensions)?;
        for coefficient in &row.coeffs {
            coeffs.push(self.copy_int(coefficient)?);
        }
        while coeffs.len() < dimensions {
            self.tick(1)?;
            coeffs.push(BigInt::zero());
        }
        Ok(LinearConstraint {
            coeffs,
            bound: self.copy_int(&row.bound)?,
        })
    }
    fn copy_sparse_row(
        &mut self,
        row: &LinearConstraint,
        dimensions: usize,
    ) -> Attempt<SparseConstraint> {
        let mut terms = Vec::new();
        for (variable, coefficient) in row.coeffs.iter().enumerate() {
            if variable >= dimensions {
                break;
            }
            if coefficient.is_zero() {
                self.tick(1)?;
            } else {
                self.reserve(&mut terms, 1)?;
                terms.push((variable, self.copy_int(coefficient)?));
            }
        }
        Ok(SparseConstraint {
            terms,
            bound: self.copy_int(&row.bound)?,
        })
    }
}

struct SparseConstraint {
    /// Sorted strictly ascending by variable index; every coefficient is nonzero.
    terms: Vec<(usize, BigInt)>,
    bound: BigInt,
}

impl SparseConstraint {
    fn coeff(&self, variable: usize) -> Option<&BigInt> {
        self.terms
            .binary_search_by_key(&variable, |&(v, _)| v)
            .ok()
            .map(|idx| &self.terms[idx].1)
    }
}

struct Row {
    constraint: SparseConstraint,
    justification: OmegaStep,
}

struct Elimination {
    variable: usize,
    bounds: Vec<usize>,
}

enum UnitEqualitySearch {
    None,
    Equality(usize, usize),
    Contradiction(usize, usize),
}

struct Solver<'a, 'b> {
    meter: &'a mut Meter<'b>,
    inputs: &'a [LinearConstraint],
    dimensions: usize,
    rows: Vec<Row>,
    active: Vec<usize>,
    active_index: BTreeMap<Vec<(usize, BigInt)>, usize>,
    eliminations: Vec<Elimination>,
}

fn negate_terms(terms: &[(usize, BigInt)]) -> Vec<(usize, BigInt)> {
    terms
        .iter()
        .map(|(v, c)| {
            (
                *v,
                BigInt::from_sign_magnitude(!c.is_negative(), c.magnitude().clone()),
            )
        })
        .collect()
}

impl Solver<'_, '_> {
    fn record(&mut self, constraint: SparseConstraint, justification: OmegaStep) -> Attempt<usize> {
        let id = self.rows.len();
        if id >= self.meter.limits.max_rows || id >= u32::MAX as usize {
            return Err(Meter::limit(
                OmegaResource::Rows,
                self.meter.limits.max_rows,
                id.saturating_add(1),
            ));
        }
        for (_, n) in &constraint.terms {
            self.meter
                .storage(n.magnitude().limbs_le().len().saturating_mul(8))?;
        }
        self.meter.storage(
            constraint
                .bound
                .magnitude()
                .limbs_le()
                .len()
                .saturating_mul(8),
        )?;
        self.meter.reserve(&mut self.rows, 1)?;
        self.rows.push(Row {
            constraint,
            justification,
        });
        Ok(id)
    }

    fn normalize(&mut self, id: usize) -> Attempt<usize> {
        let row = &self.rows[id].constraint;
        let one = BigNat::from_u64(1);
        for (_, coefficient) in &row.terms {
            self.meter.tick(1)?;
            if coefficient.magnitude() == &one {
                return Ok(id);
            }
        }
        let mut divisor = BigNat::zero();
        for (_, coefficient) in &row.terms {
            self.meter.tick(1)?;
            divisor = if divisor.is_zero() {
                coefficient.magnitude().clone()
            } else {
                self.meter.gcd(&divisor, coefficient.magnitude())?
            };
            if divisor == one {
                return Ok(id);
            }
        }
        if divisor.is_zero() {
            return Ok(id);
        }
        let divisor = BigInt::from_sign_magnitude(false, divisor);
        let mut terms = Vec::new();
        self.meter.reserve(&mut terms, row.terms.len())?;
        for (variable, coefficient) in &row.terms {
            terms.push((*variable, self.meter.div(coefficient, &divisor)?));
        }
        let bound = self.meter.div(&row.bound, &divisor)?;
        self.record(
            SparseConstraint { terms, bound },
            OmegaStep::DivideGcd { source: id as u32 },
        )
    }

    fn insert(
        &mut self,
        id: usize,
        active: &mut Vec<usize>,
        active_index: &mut BTreeMap<Vec<(usize, BigInt)>, usize>,
    ) -> Attempt<Option<usize>> {
        let row = &self.rows[id].constraint;
        self.meter.tick(row.terms.len() as u64 + 1)?;
        if row.terms.is_empty() {
            return Ok(row.bound.is_negative().then_some(id));
        }
        if let Some(&slot) = active_index.get(&row.terms) {
            let earlier = &self.rows[active[slot]].constraint;
            self.meter.tick(
                row.bound
                    .magnitude()
                    .limbs_le()
                    .len()
                    .max(earlier.bound.magnitude().limbs_le().len()) as u64
                    + 1,
            )?;
            if row.bound < earlier.bound {
                active[slot] = id;
            }
            return Ok(None);
        }
        let negated = negate_terms(&row.terms);
        if let Some(&neg_slot) = active_index.get(&negated) {
            let other_id = active[neg_slot];
            let sum = self
                .meter
                .add(&row.bound, &self.rows[other_id].constraint.bound)?;
            if sum.is_negative() {
                let (variable, first_coeff) = &self.rows[id].constraint.terms[0];
                let variable = *variable;
                let (left, right) = if first_coeff.is_negative() {
                    (other_id, id)
                } else {
                    (id, other_id)
                };
                let contra = self.combine(left, right, variable)?;
                return Ok(Some(contra));
            }
        }
        let terms_key = self.rows[id].constraint.terms.clone();
        self.meter.reserve(active, 1)?;
        let slot = active.len();
        active.push(id);
        active_index.insert(terms_key, slot);
        Ok(None)
    }

    /// Detect a unit equality pair (`+1·v + R ≤ b` and `-1·v - R ≤ -b`), or an
    /// immediate opposite-coefficient contradiction (`+1·v + R ≤ b1`, `-1·v - R ≤ b2`
    /// with `b1 + b2 < 0`).
    fn find_unit_equality(
        &mut self,
        positive: &[usize],
        variable: usize,
    ) -> Attempt<UnitEqualitySearch> {
        let one = BigNat::from_u64(1);
        let mut equality = None;
        for &pos in positive {
            if self.rows[pos]
                .constraint
                .coeff(variable)
                .is_none_or(|c| c.magnitude() != &one)
            {
                continue;
            }
            self.meter.tick(1)?;
            let negated = negate_terms(&self.rows[pos].constraint.terms);
            let Some(&slot) = self.active_index.get(&negated) else {
                continue;
            };
            let neg = self.active[slot];
            let sum = self.meter.add(
                &self.rows[pos].constraint.bound,
                &self.rows[neg].constraint.bound,
            )?;
            if sum.is_negative() {
                return Ok(UnitEqualitySearch::Contradiction(pos, neg));
            }
            if sum.is_zero() && equality.is_none() {
                equality = Some((pos, neg));
            }
        }
        Ok(match equality {
            Some((pos, neg)) => UnitEqualitySearch::Equality(pos, neg),
            None => UnitEqualitySearch::None,
        })
    }

    fn select(&mut self) -> Attempt<Option<usize>> {
        let mut positive = vec![0usize; self.dimensions];
        let mut negative = vec![0usize; self.dimensions];
        let mut positive_unit = vec![true; self.dimensions];
        let mut negative_unit = vec![true; self.dimensions];
        let mut unit_pos: Vec<Vec<usize>> = vec![Vec::new(); self.dimensions];
        let mut unit_neg: Vec<Vec<usize>> = vec![Vec::new(); self.dimensions];
        let one = BigNat::from_u64(1);
        for &id in &self.active {
            for &(variable, ref coefficient) in &self.rows[id].constraint.terms {
                self.meter.tick(1)?;
                let unit = coefficient.magnitude() == &one;
                if coefficient.is_negative() {
                    negative[variable] += 1;
                    negative_unit[variable] &= unit;
                    if unit {
                        unit_neg[variable].push(id);
                    }
                } else {
                    positive[variable] += 1;
                    positive_unit[variable] &= unit;
                    if unit {
                        unit_pos[variable].push(id);
                    }
                }
            }
        }
        let mut selected = None;
        for variable in 0..self.dimensions {
            let pos = positive[variable];
            let neg = negative[variable];
            if pos == 0 && neg == 0 {
                continue;
            }
            if pos == 0 || neg == 0 {
                return Ok(Some(variable));
            }
            let pairs = pos.saturating_mul(neg);
            let has_unit_equality =
                if !unit_pos[variable].is_empty() && !unit_neg[variable].is_empty() {
                    let probe = if unit_pos[variable].len() <= unit_neg[variable].len() {
                        &unit_pos[variable]
                    } else {
                        &unit_neg[variable]
                    };
                    let mut found = false;
                    for &id in probe {
                        self.meter.tick(1)?;
                        let negated = negate_terms(&self.rows[id].constraint.terms);
                        if let Some(&slot) = self.active_index.get(&negated) {
                            let other = self.active[slot];
                            let sum = self.meter.add(
                                &self.rows[id].constraint.bound,
                                &self.rows[other].constraint.bound,
                            )?;
                            if sum.is_zero() || sum.is_negative() {
                                found = true;
                                break;
                            }
                        }
                    }
                    found
                } else {
                    false
                };
            let eq_shrinks = has_unit_equality && pos.saturating_add(neg) < pairs;
            let work = if eq_shrinks {
                pos.saturating_sub(1).saturating_add(neg.saturating_sub(1))
            } else {
                pairs
            };
            let unit_elim = positive_unit[variable] || negative_unit[variable] || eq_shrinks;
            // Eliminate unit equalities that strictly beat Fourier-Motzkin
            // (`p + n < p * n`) first: Gaussian substitution always shrinks
            // `active.len()` by 2 and stays exact over `ℤ`, preventing
            // intermediate row blowup on large systems while preserving
            // canonical branch selection on small systems.
            let score = (!eq_shrinks, !unit_elim, work, variable);
            if selected.as_ref().is_none_or(|(best, _)| score < *best) {
                selected = Some((score, variable));
            }
        }
        Ok(selected.map(|(_, variable)| variable))
    }

    fn combine(&mut self, left: usize, right: usize, variable: usize) -> Attempt<usize> {
        let a_mag = self.rows[left]
            .constraint
            .coeff(variable)
            .expect("positive term present")
            .magnitude()
            .clone();
        let b_mag = self.rows[right]
            .constraint
            .coeff(variable)
            .expect("negative term present")
            .magnitude()
            .clone();
        let one = BigNat::from_u64(1);
        let (left_scale, right_scale) = if a_mag == b_mag {
            self.meter.tick(1)?;
            (BigInt::from_i64(1), BigInt::from_i64(1))
        } else if a_mag == one {
            self.meter.tick(1)?;
            (
                BigInt::from_sign_magnitude(false, b_mag),
                BigInt::from_i64(1),
            )
        } else if b_mag == one {
            self.meter.tick(1)?;
            (
                BigInt::from_i64(1),
                BigInt::from_sign_magnitude(false, a_mag),
            )
        } else {
            let common = self.meter.gcd(&a_mag, &b_mag)?;
            let common = BigInt::from_sign_magnitude(false, common);
            let positive_a = BigInt::from_sign_magnitude(false, a_mag);
            let positive_b = BigInt::from_sign_magnitude(false, b_mag);
            (
                self.meter.div(&positive_b, &common)?,
                self.meter.div(&positive_a, &common)?,
            )
        };
        let left_is_one = left_scale.magnitude() == &one && !left_scale.is_negative();
        let right_is_one = right_scale.magnitude() == &one && !right_scale.is_negative();
        let a = &self.rows[left].constraint;
        let b = &self.rows[right].constraint;
        let mut terms = Vec::new();
        self.meter
            .reserve(&mut terms, a.terms.len().saturating_add(b.terms.len()))?;
        let (mut i, mut j) = (0usize, 0usize);
        while i < a.terms.len() || j < b.terms.len() {
            match (a.terms.get(i), b.terms.get(j)) {
                (Some((va, xa)), Some((vb, yb))) if va == vb => {
                    i += 1;
                    j += 1;
                    if *va == variable {
                        self.meter.tick(1)?;
                        continue;
                    }
                    let sx = if left_is_one {
                        self.meter.copy_int(xa)?
                    } else {
                        self.meter.mul(xa, &left_scale)?
                    };
                    let sy = if right_is_one {
                        self.meter.copy_int(yb)?
                    } else {
                        self.meter.mul(yb, &right_scale)?
                    };
                    let sum = self.meter.add(&sx, &sy)?;
                    if !sum.is_zero() {
                        terms.push((*va, sum));
                    }
                }
                (Some((va, xa)), Some((vb, _))) if va < vb => {
                    i += 1;
                    let sx = if left_is_one {
                        self.meter.copy_int(xa)?
                    } else {
                        self.meter.mul(xa, &left_scale)?
                    };
                    terms.push((*va, sx));
                }
                (Some((va, xa)), None) => {
                    i += 1;
                    let sx = if left_is_one {
                        self.meter.copy_int(xa)?
                    } else {
                        self.meter.mul(xa, &left_scale)?
                    };
                    terms.push((*va, sx));
                }
                (_, Some((vb, yb))) => {
                    j += 1;
                    let sy = if right_is_one {
                        self.meter.copy_int(yb)?
                    } else {
                        self.meter.mul(yb, &right_scale)?
                    };
                    terms.push((*vb, sy));
                }
                (None, None) => break,
            }
        }
        let left_bound = if left_is_one {
            self.meter.copy_int(&a.bound)?
        } else {
            self.meter.mul(&a.bound, &left_scale)?
        };
        let right_bound = if right_is_one {
            self.meter.copy_int(&b.bound)?
        } else {
            self.meter.mul(&b.bound, &right_scale)?
        };
        let bound = self.meter.add(&left_bound, &right_bound)?;
        // The retained justification can be large even when cancellation
        // produces a tiny row, so charge its magnitudes before cloning them.
        let left_scale = self.meter.copy_nat(left_scale.magnitude())?;
        let right_scale = self.meter.copy_nat(right_scale.magnitude())?;
        self.record(
            SparseConstraint { terms, bound },
            OmegaStep::Combine {
                left: left as u32,
                right: right as u32,
                left_scale,
                right_scale,
            },
        )
    }

    fn eliminate(&mut self, variable: usize) -> Attempt<Option<usize>> {
        let (mut positive, mut negative, mut next) = (Vec::new(), Vec::new(), Vec::new());
        let mut next_index = BTreeMap::new();
        for &id in &self.active {
            self.meter.tick(1)?;
            match self.rows[id].constraint.coeff(variable) {
                None => {
                    self.meter.reserve(&mut next, 1)?;
                    let slot = next.len();
                    next.push(id);
                    next_index.insert(self.rows[id].constraint.terms.clone(), slot);
                }
                Some(coefficient) if coefficient.is_negative() => {
                    self.meter.reserve(&mut negative, 1)?;
                    negative.push(id);
                }
                Some(_) => {
                    self.meter.reserve(&mut positive, 1)?;
                    positive.push(id);
                }
            }
        }
        let mut bounds = Vec::new();
        self.meter
            .reserve(&mut bounds, positive.len().saturating_add(negative.len()))?;
        bounds.extend_from_slice(&positive);
        bounds.extend_from_slice(&negative);
        self.meter.reserve(&mut self.eliminations, 1)?;
        self.eliminations.push(Elimination { variable, bounds });
        // Gaussian substitution for unit equalities: if `eq_pos` (`v + R ≤ b`)
        // and `eq_neg` (`-v - R ≤ -b`) hold simultaneously, `v = b - R ∈ ℤ`
        // uniquely, so combining only against `(eq_pos, eq_neg)` is exact over ℤ
        // in `O(p + n)` instead of `O(p * n)` Fourier-Motzkin cross-products.
        match self.find_unit_equality(&positive, variable)? {
            UnitEqualitySearch::Contradiction(left, right) => {
                self.meter.tick(1)?;
                let id = self.combine(left, right, variable)?;
                let id = self.normalize(id)?;
                if let Some(contradiction) = self.insert(id, &mut next, &mut next_index)? {
                    return Ok(Some(contradiction));
                }
            }
            UnitEqualitySearch::Equality(eq_pos, eq_neg) => {
                for &left in &positive {
                    if left == eq_pos {
                        continue;
                    }
                    self.meter.tick(1)?;
                    let id = self.combine(left, eq_neg, variable)?;
                    let id = self.normalize(id)?;
                    if let Some(contradiction) = self.insert(id, &mut next, &mut next_index)? {
                        return Ok(Some(contradiction));
                    }
                }
                for &right in &negative {
                    if right == eq_neg {
                        continue;
                    }
                    self.meter.tick(1)?;
                    let id = self.combine(eq_pos, right, variable)?;
                    let id = self.normalize(id)?;
                    if let Some(contradiction) = self.insert(id, &mut next, &mut next_index)? {
                        return Ok(Some(contradiction));
                    }
                }
            }
            UnitEqualitySearch::None => {
                for &left in &positive {
                    for &right in &negative {
                        self.meter.tick(1)?;
                        let id = self.combine(left, right, variable)?;
                        let id = self.normalize(id)?;
                        if let Some(contradiction) = self.insert(id, &mut next, &mut next_index)? {
                            return Ok(Some(contradiction));
                        }
                    }
                }
            }
        }
        self.active = next;
        self.active_index = next_index;
        Ok(None)
    }

    fn certificate(&mut self, conclusion: usize) -> Attempt<OmegaCertificate> {
        // Keep only contradiction ancestors; an iterative DAG walk never turns
        // a long elimination history into host recursion.
        let mut needed = Vec::new();
        self.meter.reserve(&mut needed, self.rows.len())?;
        needed.resize(self.rows.len(), false);
        needed[conclusion] = true;
        for id in (0..=conclusion).rev() {
            self.meter.tick(1)?;
            if !needed[id] {
                continue;
            }
            match self.rows[id].justification {
                OmegaStep::Input { .. } => {}
                OmegaStep::Combine { left, right, .. } => {
                    needed[left as usize] = true;
                    needed[right as usize] = true;
                }
                OmegaStep::DivideGcd { source } => needed[source as usize] = true,
            }
        }
        let mut ids = Vec::new();
        self.meter.reserve(&mut ids, self.rows.len())?;
        ids.resize(self.rows.len(), 0u32);
        let mut steps = Vec::new();
        for (id, keep) in needed.into_iter().enumerate() {
            self.meter.tick(1)?;
            if !keep {
                continue;
            }
            ids[id] = steps.len() as u32;
            let step = match &self.rows[id].justification {
                OmegaStep::Input { index } => OmegaStep::Input { index: *index },
                OmegaStep::Combine {
                    left,
                    right,
                    left_scale,
                    right_scale,
                } => OmegaStep::Combine {
                    left: ids[*left as usize],
                    right: ids[*right as usize],
                    left_scale: self.meter.copy_nat(left_scale)?,
                    right_scale: self.meter.copy_nat(right_scale)?,
                },
                OmegaStep::DivideGcd { source } => OmegaStep::DivideGcd {
                    source: ids[*source as usize],
                },
            };
            self.meter.reserve(&mut steps, 1)?;
            steps.push(step);
        }
        let mut inputs = Vec::new();
        self.meter.reserve(&mut inputs, self.inputs.len())?;
        for input in self.inputs {
            inputs.push(self.meter.copy_row(input, input.coeffs.len())?);
        }
        Ok(OmegaCertificate {
            version: OMEGA_CERTIFICATE_VERSION,
            inputs,
            steps,
            conclusion: ids[conclusion],
        })
    }

    fn witness(&mut self) -> Attempt<Vec<BigInt>> {
        let mut witness = Vec::new();
        self.meter.reserve(&mut witness, self.dimensions)?;
        witness.resize_with(self.dimensions, BigInt::zero);
        for elimination in self.eliminations.iter().rev() {
            let (mut lower, mut upper): (Option<BigInt>, Option<BigInt>) = (None, None);
            for &id in &elimination.bounds {
                let row = &self.rows[id].constraint;
                let mut remaining = self.meter.copy_int(&row.bound)?;
                let mut elim_coeff = None;
                for &(variable, ref coefficient) in &row.terms {
                    self.meter.tick(1)?;
                    if variable == elimination.variable {
                        elim_coeff = Some(coefficient);
                        continue;
                    }
                    let value = &witness[variable];
                    if value.is_zero() {
                        continue;
                    }
                    let term = self.meter.mul(coefficient, value)?;
                    remaining = self.meter.sub(&remaining, &term)?;
                }
                let coefficient = elim_coeff.expect("eliminated variable present in bound");
                // Euclidean division is floor for a positive divisor, ceiling
                // for a negative divisor: the exact integer bounds on a*x<=b.
                let value = self.meter.div(&remaining, coefficient)?;
                if coefficient.is_negative() {
                    if lower.as_ref().is_none_or(|old| value > *old) {
                        lower = Some(value);
                    }
                } else if upper.as_ref().is_none_or(|old| value < *old) {
                    upper = Some(value);
                }
            }
            if let (Some(lower), Some(upper)) = (&lower, &upper)
                && lower > upper
            {
                return Err(OmegaInconclusive::IntegerSearchRequired);
            }
            witness[elimination.variable] = match (lower, upper) {
                (Some(lower), _) if lower > BigInt::zero() => lower,
                (_, Some(upper)) if upper.is_negative() => upper,
                _ => BigInt::zero(),
            };
        }
        if !satisfies(self.inputs, &witness, self.meter)? {
            return Err(OmegaInconclusive::IntegerSearchRequired);
        }
        Ok(witness)
    }

    fn run(&mut self) -> Attempt<Result<OmegaCertificate, Vec<BigInt>>> {
        let mut active = Vec::new();
        let mut active_index = BTreeMap::new();
        for index in 0..self.inputs.len() {
            let constraint = self
                .meter
                .copy_sparse_row(&self.inputs[index], self.dimensions)?;
            let id = self.record(
                constraint,
                OmegaStep::Input {
                    index: index as u32,
                },
            )?;
            let id = self.normalize(id)?;
            if let Some(contradiction) = self.insert(id, &mut active, &mut active_index)? {
                return self.certificate(contradiction).map(Ok);
            }
        }
        self.active = active;
        self.active_index = active_index;
        while let Some(variable) = self.select()? {
            if let Some(contradiction) = self.eliminate(variable)? {
                return self.certificate(contradiction).map(Ok);
            }
        }
        self.witness().map(Err)
    }
}

fn satisfies(
    inputs: &[LinearConstraint],
    witness: &[BigInt],
    meter: &mut Meter<'_>,
) -> Attempt<bool> {
    let dimensions = meter.dimensions(inputs)?;
    if witness.len() != dimensions {
        return Ok(false);
    }
    for value in witness {
        meter.integer(value)?;
    }
    for row in inputs {
        let mut total = BigInt::zero();
        for (coefficient, value) in row.coeffs.iter().zip(witness) {
            if coefficient.is_zero() || value.is_zero() {
                meter.tick(1)?;
                continue;
            }
            let term = meter.mul(coefficient, value)?;
            total = meter.add(&total, &term)?;
        }
        meter.tick(1)?;
        if total > row.bound {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Check a witness independently of elimination history. A resource stop is
/// never interpreted as `false`.
pub fn check_witness(
    inputs: &[LinearConstraint],
    witness: &[BigInt],
    limits: OmegaLimits,
) -> Attempt<bool> {
    let mut never_cancel = || false;
    satisfies(
        inputs,
        witness,
        &mut Meter {
            limits,
            used: 0,
            bytes: 0,
            cancelled: &mut never_cancel,
        },
    )
}

/// Run the native solver with explicit deterministic resource bounds.
pub fn solve(inputs: &[LinearConstraint], limits: OmegaLimits) -> OmegaOutcome {
    solve_with_cancel(inputs, limits, &mut || false)
}

/// As [`solve`], with cooperative cancellation at every metered step.
pub fn solve_with_cancel(
    inputs: &[LinearConstraint],
    limits: OmegaLimits,
    cancelled: &mut dyn FnMut() -> bool,
) -> OmegaOutcome {
    solve_internal(inputs, limits, cancelled, false)
}

/// Extend elimination with bounded exact integer case search. This can close
/// goals the pinned Reference refuses, so embeddings must select it explicitly
/// for their frontier lane rather than widening a faithful tactic silently.
pub fn solve_with_integer_search(inputs: &[LinearConstraint], limits: OmegaLimits) -> OmegaOutcome {
    solve_with_integer_search_and_cancel(inputs, limits, &mut || false)
}

/// As [`solve_with_integer_search`], with cancellation throughout elimination,
/// rational reconstruction, branch construction and witness validation.
pub fn solve_with_integer_search_and_cancel(
    inputs: &[LinearConstraint],
    limits: OmegaLimits,
    cancelled: &mut dyn FnMut() -> bool,
) -> OmegaOutcome {
    solve_internal(inputs, limits, cancelled, true)
}

fn solve_internal(
    inputs: &[LinearConstraint],
    limits: OmegaLimits,
    cancelled: &mut dyn FnMut() -> bool,
    integer_search: bool,
) -> OmegaOutcome {
    let mut meter = Meter {
        limits,
        used: 0,
        bytes: 0,
        cancelled,
    };
    let result = if integer_search {
        branch::solve(inputs, &mut meter)
    } else {
        meter.dimensions(inputs).and_then(|dimensions| {
            Solver {
                meter: &mut meter,
                inputs,
                dimensions,
                rows: Vec::new(),
                active: Vec::new(),
                active_index: BTreeMap::new(),
                eliminations: Vec::new(),
            }
            .run()
            .map(|result| match result {
                Ok(certificate) => branch::Result::Linear(certificate),
                Err(witness) => branch::Result::Sat(witness),
            })
        })
    };
    match result {
        Ok(branch::Result::Linear(certificate)) => OmegaOutcome::Unsat {
            certificate,
            steps_used: meter.used,
        },
        Ok(branch::Result::Branches(certificate)) => OmegaOutcome::UnsatBranches {
            certificate,
            steps_used: meter.used,
        },
        Ok(branch::Result::Sat(witness)) => OmegaOutcome::Sat {
            witness,
            steps_used: meter.used,
        },
        Err(reason) => OmegaOutcome::Inconclusive {
            reason,
            steps_used: meter.used,
        },
    }
}

#[cfg(test)]
mod tests;
