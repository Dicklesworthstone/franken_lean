//! A run receipt is evidence for a particular set, not a source of expected inputs.
//! Reconstruct the canonical stream from the caller's roots and a fresh release
//! council. This also checks framing, every link and the terminal summary without
//! trusting field lookups in the supplied file or accepting other receipt schemas.

use super::{ReceiptWriteError, bytes_hex, json_string};
use fln::{CheckedOleanSet, CheckerPolicyV1, ConstantInfo, Name, VerificationPolicy};
use fln_hash::canon::Canonical;
use fln_hash::domain::{Digest, Domain, DomainHasher};
use std::collections::BTreeMap;
use std::io::Read;
use std::path::Path;

pub(super) struct Coverage {
    pub(super) fresh: usize,
    pub(super) prior: Vec<String>,
    // Both axes use zero-based module row numbers in the canonical receipt.
    imports: Vec<Vec<usize>>,
    receipt: Digest,
    lock: Digest,
    decisions: Digest,
}

impl Coverage {
    pub(super) fn json(&self) -> String {
        let imports = self
            .imports
            .iter()
            .map(|row| {
                format!(
                    "[{}]",
                    row.iter()
                        .map(usize::to_string)
                        .collect::<Vec<_>>()
                        .join(",")
                )
            })
            .collect::<Vec<_>>()
            .join(",");
        format!(
            concat!(
                "{{\"schema\":\"fln.check-olean.receipt-coverage/1\",",
                "\"scope\":\"supplied-roots\",\"verified\":true,",
                "\"receiptDigest\":\"{}\",\"suiteLockDigest\":\"{}\",",
                "\"decisionDigest\":\"{}\",\"freshDecisions\":{},",
                "\"identicalPriorAdmissions\":{},\"prior\":[{}],\"importRows\":[{}]}}"
            ),
            self.receipt.to_hex(),
            self.lock.to_hex(),
            self.decisions.to_hex(),
            self.fresh,
            self.prior.len(),
            self.prior.join(","),
            imports
        )
    }
}

fn mismatch(detail: impl Into<String>) -> ReceiptWriteError {
    ReceiptWriteError::Coverage {
        detail: detail.into(),
    }
}

/// Read at most the regenerated size plus one byte, including on a concurrently
/// extended file. An exact prefix without the final newline is not a receipt.
fn compare(path: &Path, expected: &[u8]) -> Result<(), ReceiptWriteError> {
    let metadata = std::fs::symlink_metadata(path).map_err(|error| ReceiptWriteError::Input {
        detail: format!("cannot inspect receipt {}: {error}", path.display()),
    })?;
    if !metadata.is_file() {
        return Err(ReceiptWriteError::Input {
            detail: format!("receipt {} must be a regular file", path.display()),
        });
    }
    let io_error = |error| ReceiptWriteError::Resource {
        detail: format!("cannot read receipt {}: {error}", path.display()),
    };
    let mut file = std::fs::File::open(path).map_err(io_error)?;
    let mut buffer = [0_u8; 16384];
    let mut offset = 0;
    loop {
        let remaining = &expected[offset..];
        let limit = buffer.len().min(remaining.len().saturating_add(1));
        let len = match file.read(&mut buffer[..limit]) {
            Ok(0) if remaining.is_empty() => return Ok(()),
            Ok(len) => len,
            Err(error) if error.kind() == std::io::ErrorKind::Interrupted => continue,
            Err(error) => return Err(io_error(error)),
        };
        if len == 0 || remaining.get(..len) != Some(&buffer[..len]) {
            let first = offset
                + remaining
                    .iter()
                    .zip(&buffer[..len])
                    .take_while(|(a, b)| a == b)
                    .count();
            let line = expected[..first]
                .iter()
                .filter(|&&byte| byte == b'\n')
                .count()
                + 1;
            return Err(mismatch(format!(
                "closed run differs at row {line}, byte {first}"
            )));
        }
        offset += len;
    }
}

fn bind_name(hasher: &mut DomainHasher, name: &Name) {
    let bytes = name.to_canonical_bytes();
    hasher.update(&(bytes.len() as u64).to_le_bytes());
    hasher.update(&bytes);
}

pub(super) fn verify(
    path: &Path,
    canonical: &str,
    checked: &CheckedOleanSet,
    policy: VerificationPolicy,
) -> Result<Coverage, ReceiptWriteError> {
    if policy != VerificationPolicy::Release {
        return Err(mismatch("verification requires the release policy"));
    }
    compare(path, canonical.as_bytes())?;
    let receipt = DomainHasher::new(Domain::ArtifactProduct)
        .update(canonical.as_bytes())
        .finalize();
    let lock = DomainHasher::new(Domain::ArtifactProduct)
        .update(include_bytes!("../../../SUITE.lock"))
        .finalize();
    let mut hasher = DomainHasher::new(Domain::TransparencyLeaf);
    hasher.update(b"fln.check-olean.receipt-coverage/1\0");
    hasher.update(&receipt.0);
    hasher.update(&lock.0);
    let mut fresh = 0;
    let mut prior = Vec::new();
    let mut indices = BTreeMap::new();
    for module in &checked.modules {
        if indices.insert(&module.name, 0).is_some() {
            return Err(mismatch("duplicate checked module"));
        }
    }
    for (index, slot) in indices.values_mut().enumerate() {
        *slot = index;
    }
    let mut imports = Vec::with_capacity(checked.modules.len());
    imports.resize_with(checked.modules.len(), Vec::new);
    // The admission engine returns modules in serial publication order even
    // under parallel checking. The first copy is the one retained by import.
    let mut owners: BTreeMap<&Name, (&Name, &ConstantInfo)> = BTreeMap::new();
    for module in &checked.modules {
        bind_name(&mut hasher, &module.name);
        let dependencies = &mut imports[indices[&module.name]];
        for import in &module.decoded.module.imports {
            let Some(&dependency) = indices.get(&import.module) else {
                return Err(mismatch("decoded import has no checked module"));
            };
            dependencies.push(dependency);
        }
        let mut expected = BTreeMap::new();
        for info in &module.decoded.constants {
            if expected.insert(info.name(), info).is_some() {
                return Err(mismatch("duplicate declaration in decoded module"));
            }
        }
        hasher.update(&(expected.len() as u64).to_le_bytes());
        for row in &module.declarations {
            let problem = |detail: &str| {
                mismatch(format!(
                    "{} in module {}: {detail}",
                    row.name.to_display_string(),
                    module.name.to_display_string()
                ))
            };
            let info = expected
                .remove(&row.name)
                .ok_or_else(|| problem("unexpected or repeated decision"))?;
            if row.checker.is_none() {
                return Err(problem("no checker agreement"));
            }
            bind_name(&mut hasher, &row.name);
            match row.policy_decision {
                Some(decision) => {
                    if decision != CheckerPolicyV1.decide(policy, decision.content, decision.risks)
                    {
                        return Err(problem("decision differs from release policy"));
                    }
                    hasher.update(&[1]);
                    hasher.update(&decision.content.bytes());
                    owners.entry(info.name()).or_insert((&module.name, info));
                    fresh += 1;
                }
                None => {
                    // A subsumed axiom may also have no decision. Structural
                    // equality with the published copy is required here.
                    let Some(&(origin, original)) = owners.get(&row.name) else {
                        return Err(problem("missing prior admission"));
                    };
                    if original != info {
                        return Err(problem("prior admission is not identical"));
                    }
                    hasher.update(&[0]);
                    bind_name(&mut hasher, origin);
                    prior.push(format!(
                        "{{\"module\":{},\"declaration\":{},\"origin\":{},\"moduleHex\":\"{}\",\"declarationHex\":\"{}\",\"originHex\":\"{}\"}}",
                        json_string(&module.name.to_display_string()), json_string(&row.name.to_display_string()),
                        json_string(&origin.to_display_string()), bytes_hex(&module.name.to_canonical_bytes()),
                        bytes_hex(&row.name.to_canonical_bytes()), bytes_hex(&origin.to_canonical_bytes())
                    ));
                }
            }
        }
        if let Some((name, _)) = expected.first_key_value() {
            return Err(mismatch(format!(
                "missing decision for {} in module {}",
                name.to_display_string(),
                module.name.to_display_string()
            )));
        }
    }
    Ok(Coverage {
        fresh,
        prior,
        imports,
        receipt,
        lock,
        decisions: hasher.finalize(),
    })
}
