//! Linear replay checker and canonical bounded V1 codec (`FLNEGRPH`) for
//! `egraph` equality certificates (FL-INV-06, §12.3).
//!
//! Neither routine runs e-graph search or e-matching, and neither grants proof
//! or environment-admission authority: verified certificates return plain
//! [`CheckedEquality`] data only.

use std::collections::BTreeMap;
use std::fmt;

use fln_core::name::{LeafView, Name};

use super::{EGraphInconclusive, EGraphLimits, EGraphMeter, EGraphRule, GroundTerm, Pattern};

/// Current canonical e-graph certificate format version.
pub const EGRAPH_CERTIFICATE_VERSION: u32 = 1;

const MAGIC: &[u8; 8] = b"FLNEGRPH";

const NAME_TAG_STR: u8 = 0;
const NAME_TAG_NUM: u8 = 1;
const NAME_TAG_NUM_OVERFLOW: u8 = 2;

const STEP_TAG_REFL: u8 = 0;
const STEP_TAG_RULE: u8 = 1;
const STEP_TAG_SYMM: u8 = 2;
const STEP_TAG_TRANS: u8 = 3;
const STEP_TAG_CONGR: u8 = 4;

/// One interned ground term node inside an [`EGraphCertificate`] bottom-up DAG.
///
/// Every child index in `args` must be strictly less than this term's index in
/// [`EGraphCertificate::terms`], guaranteeing acyclicity in one linear pass.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct EGraphCertTerm {
    pub head: Name,
    pub args: Vec<u32>,
}

/// One forward-only proof step inside an [`EGraphCertificate`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum EGraphStep {
    /// Reflexivity: proves `terms[term] = terms[term]`.
    Refl { term: u32 },
    /// Syntactic rule application: proves `rules[rule_index].lhs[substitution] =
    /// rules[rule_index].rhs[substitution]`.
    Rule {
        rule_index: u32,
        substitution: Vec<u32>,
    },
    /// Symmetry: given `step` proving `a = b`, proves `b = a`.
    Symm { step: u32 },
    /// Transitivity: given `left` (`a = b`) and `right` (`b = c`), proves `a = c`.
    Trans { left: u32, right: u32 },
    /// Congruence: given `args[i]` proving `a_i = b_i`, proves
    /// `head(a_0, ..., a_{n-1}) = head(b_0, ..., b_{n-1})`.
    Congr { head: Name, args: Vec<u32> },
}

/// Self-contained versioned equality certificate emitted by the e-graph engine.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EGraphCertificate {
    pub version: u32,
    pub terms: Vec<EGraphCertTerm>,
    pub lhs: u32,
    pub rhs: u32,
    pub steps: Vec<EGraphStep>,
    pub conclusion: u32,
}

/// Plain checked-equality summary returned by [`check`]; grants zero kernel
/// admission authority.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CheckedEquality {
    pub step_count: usize,
    pub term_count: usize,
}

/// Typed certificate replay or framing failure; distinct from [`EGraphInconclusive`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum EGraphCertificateError {
    UnsupportedVersion(u32),
    InputMismatch,
    TermCycle {
        term: u32,
        child: u32,
    },
    InvalidTermRef {
        step: u32,
        term: u32,
    },
    InvalidRule {
        step: u32,
        rule_index: u32,
    },
    SubstitutionArity {
        step: u32,
        expected: u32,
        actual: usize,
    },
    InvalidPatternVar {
        step: u32,
        var: u32,
        var_count: u32,
    },
    Parent {
        step: u32,
        parent: u32,
    },
    TransitivityMismatch {
        step: u32,
    },
    Conclusion,
    Encoding(&'static str),
    Inconclusive(EGraphInconclusive),
}

impl From<EGraphInconclusive> for EGraphCertificateError {
    fn from(value: EGraphInconclusive) -> Self {
        Self::Inconclusive(value)
    }
}

impl fmt::Display for EGraphCertificateError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::UnsupportedVersion(v) => write!(f, "unsupported e-graph certificate version {v}"),
            Self::InputMismatch => write!(f, "e-graph certificate input mismatch"),
            Self::TermCycle { term, child } => {
                write!(
                    f,
                    "e-graph term {term} references non-earlier child {child}"
                )
            }
            Self::InvalidTermRef { step, term } => {
                write!(f, "e-graph step {step} references invalid term {term}")
            }
            Self::InvalidRule { step, rule_index } => {
                write!(
                    f,
                    "e-graph step {step} references unknown rule {rule_index}"
                )
            }
            Self::SubstitutionArity {
                step,
                expected,
                actual,
            } => write!(
                f,
                "e-graph step {step} substitution arity mismatch: expected {expected}, got {actual}"
            ),
            Self::InvalidPatternVar {
                step,
                var,
                var_count,
            } => write!(
                f,
                "e-graph step {step} rule references variable {var} >= {var_count}"
            ),
            Self::Parent { step, parent } => {
                write!(
                    f,
                    "e-graph step {step} references invalid parent step {parent}"
                )
            }
            Self::TransitivityMismatch { step } => {
                write!(f, "e-graph transitivity step {step} endpoints do not match")
            }
            Self::Conclusion => write!(f, "e-graph conclusion does not match expected endpoints"),
            Self::Encoding(reason) => write!(f, "malformed e-graph certificate encoding: {reason}"),
            Self::Inconclusive(reason) => write!(f, "e-graph certificate inconclusive: {reason:?}"),
        }
    }
}

type Checked<T> = Result<T, EGraphCertificateError>;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct CanonNode {
    pub(crate) head: Name,
    pub(crate) args: Vec<u32>,
}

pub(crate) struct CanonPool {
    pub(crate) nodes: Vec<CanonNode>,
    pub(crate) depths: Vec<usize>,
    intern: BTreeMap<CanonNode, u32>,
}

impl CanonPool {
    pub(crate) fn new() -> Self {
        Self {
            nodes: Vec::new(),
            depths: Vec::new(),
            intern: BTreeMap::new(),
        }
    }

    pub(crate) fn intern(
        &mut self,
        head: Name,
        args: Vec<u32>,
        meter: &mut EGraphMeter<'_>,
    ) -> Checked<u32> {
        meter.tick(1)?;
        meter.check_arity(args.len())?;
        let depth = args
            .iter()
            .map(|&a| self.depths[a as usize].saturating_add(1))
            .max()
            .unwrap_or(0);
        meter.check_depth(depth)?;
        let node = CanonNode { head, args };
        if let Some(&id) = self.intern.get(&node) {
            return Ok(id);
        }
        if self.nodes.len() >= meter.limits.max_terms {
            return Err(EGraphInconclusive::TermLimit.into());
        }
        let id = u32::try_from(self.nodes.len()).map_err(|_| EGraphInconclusive::TermLimit)?;
        self.nodes.push(node.clone());
        self.depths.push(depth);
        self.intern.insert(node, id);
        Ok(id)
    }

    pub(crate) fn intern_ground(
        &mut self,
        term: &GroundTerm,
        meter: &mut EGraphMeter<'_>,
    ) -> Checked<u32> {
        enum Task<'a> {
            Visit(&'a GroundTerm, usize),
            Build(&'a Name, usize),
        }
        let mut stack = vec![Task::Visit(term, 0)];
        let mut out: Vec<u32> = Vec::new();
        while let Some(task) = stack.pop() {
            meter.tick(1)?;
            match task {
                Task::Visit(node, depth) => {
                    meter.check_depth(depth)?;
                    meter.check_arity(node.args.len())?;
                    stack.push(Task::Build(&node.head, node.args.len()));
                    for arg in node.args.iter().rev() {
                        stack.push(Task::Visit(arg, depth + 1));
                    }
                }
                Task::Build(head, arity) => {
                    let start = out.len() - arity;
                    let args = out.split_off(start);
                    let id = self.intern(head.clone(), args, meter)?;
                    out.push(id);
                }
            }
        }
        Ok(out.pop().expect("ground term interned"))
    }

    pub(crate) fn instantiate_pattern(
        &mut self,
        pattern: &Pattern,
        var_count: u32,
        subst_canon: &[u32],
        step: u32,
        meter: &mut EGraphMeter<'_>,
    ) -> Checked<u32> {
        enum Task<'a> {
            Visit(&'a Pattern, usize),
            Build(&'a Name, usize),
        }
        let mut stack = vec![Task::Visit(pattern, 0)];
        let mut out: Vec<u32> = Vec::new();
        while let Some(task) = stack.pop() {
            meter.tick(1)?;
            match task {
                Task::Visit(node, depth) => {
                    meter.check_depth(depth)?;
                    match node {
                        Pattern::Var(v) => {
                            if *v >= var_count {
                                return Err(EGraphCertificateError::InvalidPatternVar {
                                    step,
                                    var: *v,
                                    var_count,
                                });
                            }
                            out.push(subst_canon[*v as usize]);
                        }
                        Pattern::App { head, args } => {
                            meter.check_arity(args.len())?;
                            stack.push(Task::Build(head, args.len()));
                            for arg in args.iter().rev() {
                                stack.push(Task::Visit(arg, depth + 1));
                            }
                        }
                    }
                }
                Task::Build(head, arity) => {
                    let start = out.len() - arity;
                    let args = out.split_off(start);
                    let id = self.intern(head.clone(), args, meter)?;
                    out.push(id);
                }
            }
        }
        Ok(out.pop().expect("pattern instantiated"))
    }
}

pub(crate) struct ReplayedCertificate {
    pub(crate) pool: CanonPool,
    pub(crate) cert_to_canon: Vec<u32>,
    pub(crate) step_endpoints: Vec<(u32, u32)>,
    pub(crate) conclusion_lhs: u32,
    pub(crate) conclusion_rhs: u32,
}

pub(crate) fn replay_internal(
    rules: &[EGraphRule],
    expected_lhs: &GroundTerm,
    expected_rhs: &GroundTerm,
    certificate: &EGraphCertificate,
    meter: &mut EGraphMeter<'_>,
) -> Checked<ReplayedCertificate> {
    if certificate.version != EGRAPH_CERTIFICATE_VERSION {
        return Err(EGraphCertificateError::UnsupportedVersion(
            certificate.version,
        ));
    }
    if certificate.terms.len() > meter.limits.max_terms {
        return Err(EGraphInconclusive::TermLimit.into());
    }
    if certificate.steps.len() > meter.limits.max_cert_steps {
        return Err(EGraphInconclusive::CertStepLimit.into());
    }
    if (certificate.lhs as usize) >= certificate.terms.len()
        || (certificate.rhs as usize) >= certificate.terms.len()
    {
        return Err(EGraphCertificateError::InputMismatch);
    }
    if (certificate.conclusion as usize) >= certificate.steps.len() {
        return Err(EGraphCertificateError::Conclusion);
    }

    let mut pool = CanonPool::new();
    let mut cert_to_canon = Vec::with_capacity(certificate.terms.len());
    for (idx, term) in certificate.terms.iter().enumerate() {
        meter.tick(1)?;
        meter.check_arity(term.args.len())?;
        let mut canon_args = Vec::with_capacity(term.args.len());
        for &child in &term.args {
            if (child as usize) >= idx {
                return Err(EGraphCertificateError::TermCycle {
                    term: idx as u32,
                    child,
                });
            }
            canon_args.push(cert_to_canon[child as usize]);
        }
        let cid = pool.intern(term.head.clone(), canon_args, meter)?;
        cert_to_canon.push(cid);
    }

    let expected_lhs_canon = pool.intern_ground(expected_lhs, meter)?;
    let expected_rhs_canon = pool.intern_ground(expected_rhs, meter)?;
    let cert_lhs_canon = cert_to_canon[certificate.lhs as usize];
    let cert_rhs_canon = cert_to_canon[certificate.rhs as usize];
    if cert_lhs_canon != expected_lhs_canon || cert_rhs_canon != expected_rhs_canon {
        return Err(EGraphCertificateError::InputMismatch);
    }

    let mut step_endpoints: Vec<(u32, u32)> = Vec::with_capacity(certificate.steps.len());
    for (idx, step) in certificate.steps.iter().enumerate() {
        meter.tick(1)?;
        let step_u32 = idx as u32;
        let pair = match step {
            EGraphStep::Refl { term } => {
                let &cid = cert_to_canon.get(*term as usize).ok_or(
                    EGraphCertificateError::InvalidTermRef {
                        step: step_u32,
                        term: *term,
                    },
                )?;
                (cid, cid)
            }
            EGraphStep::Rule {
                rule_index,
                substitution,
            } => {
                let Some(rule) = rules.get(*rule_index as usize) else {
                    return Err(EGraphCertificateError::InvalidRule {
                        step: step_u32,
                        rule_index: *rule_index,
                    });
                };
                if substitution.len() != rule.var_count as usize {
                    return Err(EGraphCertificateError::SubstitutionArity {
                        step: step_u32,
                        expected: rule.var_count,
                        actual: substitution.len(),
                    });
                }
                let mut subst_canon = Vec::with_capacity(substitution.len());
                for &tid in substitution {
                    let &cid = cert_to_canon.get(tid as usize).ok_or(
                        EGraphCertificateError::InvalidTermRef {
                            step: step_u32,
                            term: tid,
                        },
                    )?;
                    subst_canon.push(cid);
                }
                let l = pool.instantiate_pattern(
                    &rule.lhs,
                    rule.var_count,
                    &subst_canon,
                    step_u32,
                    meter,
                )?;
                let r = pool.instantiate_pattern(
                    &rule.rhs,
                    rule.var_count,
                    &subst_canon,
                    step_u32,
                    meter,
                )?;
                (l, r)
            }
            EGraphStep::Symm { step: parent } => {
                if (*parent as usize) >= idx {
                    return Err(EGraphCertificateError::Parent {
                        step: step_u32,
                        parent: *parent,
                    });
                }
                let (l, r) = step_endpoints[*parent as usize];
                (r, l)
            }
            EGraphStep::Trans { left, right } => {
                if (*left as usize) >= idx {
                    return Err(EGraphCertificateError::Parent {
                        step: step_u32,
                        parent: *left,
                    });
                }
                if (*right as usize) >= idx {
                    return Err(EGraphCertificateError::Parent {
                        step: step_u32,
                        parent: *right,
                    });
                }
                let (a, b1) = step_endpoints[*left as usize];
                let (b2, c) = step_endpoints[*right as usize];
                if b1 != b2 {
                    return Err(EGraphCertificateError::TransitivityMismatch { step: step_u32 });
                }
                (a, c)
            }
            EGraphStep::Congr { head, args } => {
                meter.check_arity(args.len())?;
                let mut lhs_args = Vec::with_capacity(args.len());
                let mut rhs_args = Vec::with_capacity(args.len());
                for &parent in args {
                    if (parent as usize) >= idx {
                        return Err(EGraphCertificateError::Parent {
                            step: step_u32,
                            parent,
                        });
                    }
                    let (al, ar) = step_endpoints[parent as usize];
                    lhs_args.push(al);
                    rhs_args.push(ar);
                }
                let l = pool.intern(head.clone(), lhs_args, meter)?;
                let r = pool.intern(head.clone(), rhs_args, meter)?;
                (l, r)
            }
        };
        step_endpoints.push(pair);
    }

    let (concl_lhs, concl_rhs) = step_endpoints[certificate.conclusion as usize];
    if concl_lhs != expected_lhs_canon || concl_rhs != expected_rhs_canon {
        return Err(EGraphCertificateError::Conclusion);
    }

    Ok(ReplayedCertificate {
        pool,
        cert_to_canon,
        step_endpoints,
        conclusion_lhs: concl_lhs,
        conclusion_rhs: concl_rhs,
    })
}

// FLN-FL-INV-06-CERTIFICATE-BOUNDARY: egraph-certificate-check
/// Replay and validate an untrusted [`EGraphCertificate`] against `rules`,
/// `expected_lhs`, and `expected_rhs` under explicit limits and cancellation.
pub fn check(
    rules: &[EGraphRule],
    expected_lhs: &GroundTerm,
    expected_rhs: &GroundTerm,
    certificate: &EGraphCertificate,
    limits: EGraphLimits,
    cancel: &mut dyn FnMut() -> bool,
) -> Checked<CheckedEquality> {
    let mut meter = EGraphMeter::new(limits, cancel);
    let replayed = replay_internal(rules, expected_lhs, expected_rhs, certificate, &mut meter)?;
    Ok(CheckedEquality {
        step_count: replayed.step_endpoints.len(),
        term_count: replayed.pool.nodes.len(),
    })
}

// FLN-FL-INV-06-CERTIFICATE-ALIAS: egraph-certificate-check
/// Replay and validate an [`EGraphCertificate`] under default limits.
pub fn check_certificate(
    rules: &[EGraphRule],
    expected_lhs: &GroundTerm,
    expected_rhs: &GroundTerm,
    certificate: &EGraphCertificate,
) -> Checked<CheckedEquality> {
    check(
        rules,
        expected_lhs,
        expected_rhs,
        certificate,
        EGraphLimits::default(),
        &mut || false,
    )
}

// FLN-FL-INV-06-CERTIFICATE-ALIAS: egraph-certificate-check
/// Replay and validate an [`EGraphCertificate`] with explicit limits and cancellation.
pub fn check_certificate_with_cancel(
    rules: &[EGraphRule],
    expected_lhs: &GroundTerm,
    expected_rhs: &GroundTerm,
    certificate: &EGraphCertificate,
    limits: EGraphLimits,
    cancel: &mut dyn FnMut() -> bool,
) -> Checked<CheckedEquality> {
    check(
        rules,
        expected_lhs,
        expected_rhs,
        certificate,
        limits,
        cancel,
    )
}

// FLN-FL-INV-06-CERTIFICATE-ALIAS: egraph-certificate-encode
/// Serialize an [`EGraphCertificate`] into canonical bounded V1 `FLNEGRPH` bytes
/// under default limits.
pub fn encode_certificate(certificate: &EGraphCertificate) -> Checked<Vec<u8>> {
    encode(certificate, EGraphLimits::default(), &mut || false)
}

// FLN-FL-INV-06-CERTIFICATE-BOUNDARY: egraph-certificate-encode
/// Serialize an [`EGraphCertificate`] into canonical bounded V1 `FLNEGRPH` bytes
/// under explicit limits and cancellation.
pub fn encode(
    certificate: &EGraphCertificate,
    limits: EGraphLimits,
    cancel: &mut dyn FnMut() -> bool,
) -> Checked<Vec<u8>> {
    let mut meter = EGraphMeter::new(limits, cancel);
    meter.tick(1)?;
    if certificate.version != EGRAPH_CERTIFICATE_VERSION {
        return Err(EGraphCertificateError::UnsupportedVersion(
            certificate.version,
        ));
    }
    if certificate.terms.len() > limits.max_terms {
        return Err(EGraphInconclusive::TermLimit.into());
    }
    if certificate.steps.len() > limits.max_cert_steps {
        return Err(EGraphInconclusive::CertStepLimit.into());
    }
    if (certificate.lhs as usize) >= certificate.terms.len()
        || (certificate.rhs as usize) >= certificate.terms.len()
    {
        return Err(EGraphCertificateError::Encoding(
            "endpoint term out of range",
        ));
    }
    if (certificate.conclusion as usize) >= certificate.steps.len() {
        return Err(EGraphCertificateError::Encoding("conclusion out of range"));
    }

    let mut out = Vec::new();
    push_bytes(&mut out, MAGIC, &mut meter)?;
    push_u32(&mut out, certificate.version, &mut meter)?;
    push_u32(
        &mut out,
        u32::try_from(certificate.terms.len()).map_err(|_| EGraphInconclusive::TermLimit)?,
        &mut meter,
    )?;
    push_u32(&mut out, certificate.lhs, &mut meter)?;
    push_u32(&mut out, certificate.rhs, &mut meter)?;
    push_u32(
        &mut out,
        u32::try_from(certificate.steps.len()).map_err(|_| EGraphInconclusive::CertStepLimit)?,
        &mut meter,
    )?;
    push_u32(&mut out, certificate.conclusion, &mut meter)?;

    for (idx, term) in certificate.terms.iter().enumerate() {
        meter.tick(1)?;
        meter.check_arity(term.args.len())?;
        encode_name(&mut out, &term.head, &mut meter)?;
        push_u32(
            &mut out,
            u32::try_from(term.args.len()).map_err(|_| EGraphInconclusive::ArityLimit)?,
            &mut meter,
        )?;
        for &child in &term.args {
            if (child as usize) >= idx {
                return Err(EGraphCertificateError::TermCycle {
                    term: idx as u32,
                    child,
                });
            }
            push_u32(&mut out, child, &mut meter)?;
        }
    }

    for (idx, step) in certificate.steps.iter().enumerate() {
        meter.tick(1)?;
        let step_u32 = idx as u32;
        match step {
            EGraphStep::Refl { term } => {
                if (*term as usize) >= certificate.terms.len() {
                    return Err(EGraphCertificateError::InvalidTermRef {
                        step: step_u32,
                        term: *term,
                    });
                }
                push_u8(&mut out, STEP_TAG_REFL, &mut meter)?;
                push_u32(&mut out, *term, &mut meter)?;
            }
            EGraphStep::Rule {
                rule_index,
                substitution,
            } => {
                meter.check_arity(substitution.len())?;
                push_u8(&mut out, STEP_TAG_RULE, &mut meter)?;
                push_u32(&mut out, *rule_index, &mut meter)?;
                push_u32(
                    &mut out,
                    u32::try_from(substitution.len())
                        .map_err(|_| EGraphInconclusive::ArityLimit)?,
                    &mut meter,
                )?;
                for &tid in substitution {
                    if (tid as usize) >= certificate.terms.len() {
                        return Err(EGraphCertificateError::InvalidTermRef {
                            step: step_u32,
                            term: tid,
                        });
                    }
                    push_u32(&mut out, tid, &mut meter)?;
                }
            }
            EGraphStep::Symm { step: parent } => {
                if (*parent as usize) >= idx {
                    return Err(EGraphCertificateError::Parent {
                        step: step_u32,
                        parent: *parent,
                    });
                }
                push_u8(&mut out, STEP_TAG_SYMM, &mut meter)?;
                push_u32(&mut out, *parent, &mut meter)?;
            }
            EGraphStep::Trans { left, right } => {
                if (*left as usize) >= idx {
                    return Err(EGraphCertificateError::Parent {
                        step: step_u32,
                        parent: *left,
                    });
                }
                if (*right as usize) >= idx {
                    return Err(EGraphCertificateError::Parent {
                        step: step_u32,
                        parent: *right,
                    });
                }
                push_u8(&mut out, STEP_TAG_TRANS, &mut meter)?;
                push_u32(&mut out, *left, &mut meter)?;
                push_u32(&mut out, *right, &mut meter)?;
            }
            EGraphStep::Congr { head, args } => {
                meter.check_arity(args.len())?;
                push_u8(&mut out, STEP_TAG_CONGR, &mut meter)?;
                encode_name(&mut out, head, &mut meter)?;
                push_u32(
                    &mut out,
                    u32::try_from(args.len()).map_err(|_| EGraphInconclusive::ArityLimit)?,
                    &mut meter,
                )?;
                for &parent in args {
                    if (parent as usize) >= idx {
                        return Err(EGraphCertificateError::Parent {
                            step: step_u32,
                            parent,
                        });
                    }
                    push_u32(&mut out, parent, &mut meter)?;
                }
            }
        }
    }

    Ok(out)
}

// FLN-FL-INV-06-CERTIFICATE-ALIAS: egraph-certificate-decode
/// Decode bounded V1 `FLNEGRPH` bytes into a structural [`EGraphCertificate`]
/// under default limits. Semantic replay still requires [`check`].
pub fn decode_certificate(bytes: &[u8]) -> Checked<EGraphCertificate> {
    decode(bytes, EGraphLimits::default(), &mut || false)
}

// FLN-FL-INV-06-CERTIFICATE-BOUNDARY: egraph-certificate-decode
/// Decode bounded V1 `FLNEGRPH` bytes into a structural [`EGraphCertificate`]
/// under explicit limits and cancellation. Semantic replay still requires [`check`].
pub fn decode(
    bytes: &[u8],
    limits: EGraphLimits,
    cancel: &mut dyn FnMut() -> bool,
) -> Checked<EGraphCertificate> {
    let mut meter = EGraphMeter::new(limits, cancel);
    meter.tick(1)?;
    if bytes.len() > limits.max_cert_bytes {
        return Err(EGraphInconclusive::ByteLimit.into());
    }
    let mut reader = CertReader::new(bytes);
    let magic = reader.read_slice(8)?;
    if magic != MAGIC {
        return Err(EGraphCertificateError::Encoding("certificate magic"));
    }
    let version = reader.read_u32()?;
    if version != EGRAPH_CERTIFICATE_VERSION {
        return Err(EGraphCertificateError::UnsupportedVersion(version));
    }
    let term_count = reader.read_u32()? as usize;
    let lhs = reader.read_u32()?;
    let rhs = reader.read_u32()?;
    let step_count = reader.read_u32()? as usize;
    let conclusion = reader.read_u32()?;

    if term_count > limits.max_terms {
        return Err(EGraphInconclusive::TermLimit.into());
    }
    if step_count > limits.max_cert_steps {
        return Err(EGraphInconclusive::CertStepLimit.into());
    }
    if (lhs as usize) >= term_count || (rhs as usize) >= term_count {
        return Err(EGraphCertificateError::Encoding(
            "endpoint term out of range",
        ));
    }
    if (conclusion as usize) >= step_count {
        return Err(EGraphCertificateError::Encoding("conclusion out of range"));
    }

    let mut terms = Vec::with_capacity(term_count.min(1024));
    for idx in 0..term_count {
        meter.tick(1)?;
        let head = decode_name(&mut reader, &mut meter)?;
        let arity = reader.read_u32()? as usize;
        meter.check_arity(arity)?;
        let mut args = Vec::with_capacity(arity);
        for _ in 0..arity {
            meter.tick(1)?;
            let child = reader.read_u32()?;
            if (child as usize) >= idx {
                return Err(EGraphCertificateError::TermCycle {
                    term: idx as u32,
                    child,
                });
            }
            args.push(child);
        }
        terms.push(EGraphCertTerm { head, args });
    }

    let mut steps = Vec::with_capacity(step_count.min(1024));
    for idx in 0..step_count {
        meter.tick(1)?;
        let step_u32 = idx as u32;
        let step = match reader.read_u8()? {
            STEP_TAG_REFL => {
                let term = reader.read_u32()?;
                if (term as usize) >= term_count {
                    return Err(EGraphCertificateError::InvalidTermRef {
                        step: step_u32,
                        term,
                    });
                }
                EGraphStep::Refl { term }
            }
            STEP_TAG_RULE => {
                let rule_index = reader.read_u32()?;
                let arity = reader.read_u32()? as usize;
                meter.check_arity(arity)?;
                let mut substitution = Vec::with_capacity(arity);
                for _ in 0..arity {
                    meter.tick(1)?;
                    let tid = reader.read_u32()?;
                    if (tid as usize) >= term_count {
                        return Err(EGraphCertificateError::InvalidTermRef {
                            step: step_u32,
                            term: tid,
                        });
                    }
                    substitution.push(tid);
                }
                EGraphStep::Rule {
                    rule_index,
                    substitution,
                }
            }
            STEP_TAG_SYMM => {
                let parent = reader.read_u32()?;
                if (parent as usize) >= idx {
                    return Err(EGraphCertificateError::Parent {
                        step: step_u32,
                        parent,
                    });
                }
                EGraphStep::Symm { step: parent }
            }
            STEP_TAG_TRANS => {
                let left = reader.read_u32()?;
                let right = reader.read_u32()?;
                if (left as usize) >= idx {
                    return Err(EGraphCertificateError::Parent {
                        step: step_u32,
                        parent: left,
                    });
                }
                if (right as usize) >= idx {
                    return Err(EGraphCertificateError::Parent {
                        step: step_u32,
                        parent: right,
                    });
                }
                EGraphStep::Trans { left, right }
            }
            STEP_TAG_CONGR => {
                let head = decode_name(&mut reader, &mut meter)?;
                let arity = reader.read_u32()? as usize;
                meter.check_arity(arity)?;
                let mut args = Vec::with_capacity(arity);
                for _ in 0..arity {
                    meter.tick(1)?;
                    let parent = reader.read_u32()?;
                    if (parent as usize) >= idx {
                        return Err(EGraphCertificateError::Parent {
                            step: step_u32,
                            parent,
                        });
                    }
                    args.push(parent);
                }
                EGraphStep::Congr { head, args }
            }
            _ => return Err(EGraphCertificateError::Encoding("unknown step tag")),
        };
        steps.push(step);
    }

    if !reader.is_eof() {
        return Err(EGraphCertificateError::Encoding("trailing bytes"));
    }

    Ok(EGraphCertificate {
        version,
        terms,
        lhs,
        rhs,
        steps,
        conclusion,
    })
}

struct CertReader<'a> {
    bytes: &'a [u8],
    offset: usize,
}

impl<'a> CertReader<'a> {
    fn new(bytes: &'a [u8]) -> Self {
        Self { bytes, offset: 0 }
    }

    fn is_eof(&self) -> bool {
        self.offset == self.bytes.len()
    }

    fn read_u8(&mut self) -> Checked<u8> {
        let b = *self
            .bytes
            .get(self.offset)
            .ok_or(EGraphCertificateError::Encoding("unexpected eof"))?;
        self.offset += 1;
        Ok(b)
    }

    fn read_u32(&mut self) -> Checked<u32> {
        let slice = self.read_slice(4)?;
        Ok(u32::from_le_bytes(slice.try_into().expect("u32")))
    }

    fn read_u64(&mut self) -> Checked<u64> {
        let slice = self.read_slice(8)?;
        Ok(u64::from_le_bytes(slice.try_into().expect("u64")))
    }

    fn read_slice(&mut self, len: usize) -> Checked<&'a [u8]> {
        let end = self
            .offset
            .checked_add(len)
            .ok_or(EGraphCertificateError::Encoding("slice overflow"))?;
        let slice = self
            .bytes
            .get(self.offset..end)
            .ok_or(EGraphCertificateError::Encoding("unexpected eof"))?;
        self.offset = end;
        Ok(slice)
    }
}

fn push_bytes(out: &mut Vec<u8>, bytes: &[u8], meter: &mut EGraphMeter<'_>) -> Checked<()> {
    let next = out
        .len()
        .checked_add(bytes.len())
        .ok_or(EGraphInconclusive::ByteLimit)?;
    if next > meter.limits.max_cert_bytes {
        return Err(EGraphInconclusive::ByteLimit.into());
    }
    out.extend_from_slice(bytes);
    Ok(())
}

fn push_u8(out: &mut Vec<u8>, value: u8, meter: &mut EGraphMeter<'_>) -> Checked<()> {
    push_bytes(out, &[value], meter)
}

fn push_u32(out: &mut Vec<u8>, value: u32, meter: &mut EGraphMeter<'_>) -> Checked<()> {
    push_bytes(out, &value.to_le_bytes(), meter)
}

fn push_u64(out: &mut Vec<u8>, value: u64, meter: &mut EGraphMeter<'_>) -> Checked<()> {
    push_bytes(out, &value.to_le_bytes(), meter)
}

fn encode_name(out: &mut Vec<u8>, name: &Name, meter: &mut EGraphMeter<'_>) -> Checked<()> {
    enum Part {
        Str(String),
        Num(u64),
        NumOverflow(u64),
    }
    let mut parts = Vec::new();
    let mut cur = name.clone();
    while !cur.is_anonymous() {
        meter.tick(1)?;
        if parts.len() >= meter.limits.max_name_components {
            return Err(EGraphInconclusive::NameComponentLimit.into());
        }
        match cur.leaf_view() {
            LeafView::Anonymous => break,
            LeafView::Str(s) => parts.push(Part::Str(s.to_owned())),
            LeafView::Num(n) => {
                if cur.component_overflowed() {
                    parts.push(Part::NumOverflow(n));
                } else {
                    parts.push(Part::Num(n));
                }
            }
        }
        cur = cur.parent();
    }
    parts.reverse();
    let count = u32::try_from(parts.len()).map_err(|_| EGraphInconclusive::NameComponentLimit)?;
    push_u32(out, count, meter)?;
    for part in parts {
        match part {
            Part::Str(s) => {
                if s.len() > meter.limits.max_string_bytes {
                    return Err(EGraphInconclusive::StringLimit.into());
                }
                push_u8(out, NAME_TAG_STR, meter)?;
                push_u32(
                    out,
                    u32::try_from(s.len()).map_err(|_| EGraphInconclusive::StringLimit)?,
                    meter,
                )?;
                push_bytes(out, s.as_bytes(), meter)?;
            }
            Part::Num(n) => {
                push_u8(out, NAME_TAG_NUM, meter)?;
                push_u64(out, n, meter)?;
            }
            Part::NumOverflow(n) => {
                push_u8(out, NAME_TAG_NUM_OVERFLOW, meter)?;
                push_u64(out, n, meter)?;
            }
        }
    }
    Ok(())
}

fn decode_name(reader: &mut CertReader<'_>, meter: &mut EGraphMeter<'_>) -> Checked<Name> {
    let count = reader.read_u32()? as usize;
    if count > meter.limits.max_name_components {
        return Err(EGraphInconclusive::NameComponentLimit.into());
    }
    let mut name = Name::anonymous();
    for _ in 0..count {
        meter.tick(1)?;
        match reader.read_u8()? {
            NAME_TAG_STR => {
                let len = reader.read_u32()? as usize;
                if len > meter.limits.max_string_bytes {
                    return Err(EGraphInconclusive::StringLimit.into());
                }
                let raw = reader.read_slice(len)?;
                let text = std::str::from_utf8(raw)
                    .map_err(|_| EGraphCertificateError::Encoding("invalid utf-8 in name"))?;
                name = Name::str(name, text);
            }
            NAME_TAG_NUM => {
                name = Name::num(name, reader.read_u64()?);
            }
            NAME_TAG_NUM_OVERFLOW => {
                name = Name::num_overflowing(name, reader.read_u64()?);
            }
            _ => {
                return Err(EGraphCertificateError::Encoding(
                    "unknown name component tag",
                ));
            }
        }
    }
    Ok(name)
}
