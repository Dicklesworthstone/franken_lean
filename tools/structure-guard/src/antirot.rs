//! Mechanical anti-rot structural guards (`FLN-STRUCT-044..047`, bead `U1` /
//! `fln-rc1218-structure-guard-antirot-er27`).
//!
//! 100% `std`-only (zero `serde`/`serde_json`, honoring Rule D1 for the gate
//! apparatus itself) and strictly deterministic under `FL-INV-01`: **ZERO
//! `SystemTime::now()` calls anywhere in this module.** Time-bound expiry checks
//! take an explicit RFC3339 UTC timestamp via `--as-of <RFC3339>` or
//! `FLN_STRUCT_AS_OF`, plus structural monotonicity against checked-in dates.
//!
//! * `FLN-STRUCT-044` — Parity Ledger Epoch Freshness (`ci/PARITY_LEDGER.txt`
//!   field 12 `<freshness>` vs active `SUITE.lock` Reference pin tag).
//! * `FLN-STRUCT-045` — No Closed-Bead Stub Owners in `KERNEL_CONTRACT.md`
//!   (joining `fixtures: stub owner=<bead>` against `.beads/issues.jsonl`, with
//!   optional strictly non-increasing, expiry-bounded transition waiver).
//! * `FLN-STRUCT-046` — Convergence Governance Expiry (`ci/CONVERGENCE_GOVERNANCE_POLICY.json`
//!   `review.next_review` vs `policy_version`, `SUITE.lock` pin date, and explicit
//!   `--as-of <RFC3339>`).
//! * `FLN-STRUCT-047` — Benchmark / Baseline Disclosure Reconciliation
//!   (`README.md` vs `crates/fln-conformance/evidence/pg1_baseline/*.json`,
//!   `crates/fln-bench/src/bin/*.rs`, and `[[bench]]` targets).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::fs;
use std::path::Path;

use crate::SUITE_LOCK_FILE;
use crate::checks::Finding;

pub const PARITY_LEDGER_FILE: &str = "ci/PARITY_LEDGER.txt";
pub const KERNEL_CONTRACT_FILE: &str = "KERNEL_CONTRACT.md";
pub const BEADS_ISSUES_FILE: &str = ".beads/issues.jsonl";
pub const STRUCT_045_WAIVER_FILE: &str = "ci/STRUCT_045_TRANSITION_WAIVER.txt";
pub const CONVERGENCE_POLICY_FILE: &str = "ci/CONVERGENCE_GOVERNANCE_POLICY.json";
pub const README_FILE: &str = "README.md";
pub const PG1_BASELINE_DIR: &str = "crates/fln-conformance/evidence/pg1_baseline";

/// Explicit deterministic options for `structure-guard` runs (zero hidden wall clock).
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct RunOptions {
    /// Optional explicit RFC3339 UTC timestamp (`YYYY-MM-DDTHH:MM:SSZ`) passed via
    /// `--as-of` or `FLN_STRUCT_AS_OF` for expiry enforcement.
    pub as_of_utc: Option<String>,
}

/// Validate a canonical RFC3339 UTC timestamp `YYYY-MM-DDTHH:MM:SSZ`.
pub fn validate_rfc3339_utc(value: &str) -> Result<(), String> {
    let bytes = value.as_bytes();
    if bytes.len() != 20
        || bytes[4] != b'-'
        || bytes[7] != b'-'
        || bytes[10] != b'T'
        || bytes[13] != b':'
        || bytes[16] != b':'
        || bytes[19] != b'Z'
    {
        return Err(format!(
            "timestamp `{value}` must have canonical RFC3339 UTC shape `YYYY-MM-DDTHH:MM:SSZ`"
        ));
    }
    let year = parse_digits(&value[0..4])?;
    let month = parse_digits(&value[5..7])?;
    let day = parse_digits(&value[8..10])?;
    let hour = parse_digits(&value[11..13])?;
    let minute = parse_digits(&value[14..16])?;
    let second = parse_digits(&value[17..19])?;
    if !(2000..=2199).contains(&year)
        || !(1..=12).contains(&month)
        || !(1..=31).contains(&day)
        || hour > 23
        || minute > 59
        || second > 59
    {
        return Err(format!(
            "timestamp `{value}` has out-of-range calendar fields"
        ));
    }
    Ok(())
}

fn parse_digits(slice: &str) -> Result<u32, String> {
    if !slice.bytes().all(|b| b.is_ascii_digit()) {
        return Err(format!("expected ASCII digits, got `{slice}`"));
    }
    slice
        .parse::<u32>()
        .map_err(|_| format!("invalid integer `{slice}`"))
}

fn is_valid_date_prefix(s: &str) -> bool {
    let b = s.as_bytes();
    if b.len() < 10 || b[4] != b'-' || b[7] != b'-' {
        return false;
    }
    parse_digits(&s[0..4]).is_ok()
        && parse_digits(&s[5..7]).is_ok_and(|m| (1..=12).contains(&m))
        && parse_digits(&s[8..10]).is_ok_and(|d| (1..=31).contains(&d))
}

/// Run all four mechanical anti-rot checks (`FLN-STRUCT-044..047`).
pub fn audit_all(
    root: &Path,
    options: &RunOptions,
    findings: &mut Vec<Finding>,
) -> Result<(), String> {
    if let Some(as_of) = &options.as_of_utc {
        validate_rfc3339_utc(as_of)
            .map_err(|err| format!("invalid --as-of / FLN_STRUCT_AS_OF: {err}"))?;
    }
    let suite_lock_text = fs::read_to_string(root.join(SUITE_LOCK_FILE)).ok();
    let pin_tag = suite_lock_text
        .as_deref()
        .and_then(extract_reference_pin_tag);
    let suite_nightly_date = suite_lock_text.as_deref().and_then(extract_nightly_date);

    audit_parity_ledger_epoch_freshness(root, pin_tag.as_deref(), findings);
    audit_kernel_contract_stub_owners(root, options.as_of_utc.as_deref(), findings);
    audit_convergence_governance_expiry(
        root,
        suite_nightly_date.as_deref(),
        options.as_of_utc.as_deref(),
        findings,
    );
    audit_benchmark_baseline_disclosure(root, findings);
    Ok(())
}

// ---------------------------------------------------------------------------
// SUITE.lock helpers
// ---------------------------------------------------------------------------

fn extract_reference_pin_tag(suite_lock: &str) -> Option<String> {
    for line in suite_lock.lines() {
        let trimmed = line.trim();
        if trimmed.starts_with("reference ") && trimmed.contains("leanprover/lean4") {
            for token in trimmed.split_whitespace() {
                if let Some(tag) = token.strip_prefix("tag=") {
                    return Some(tag.to_string());
                }
            }
        }
    }
    None
}

fn extract_nightly_date(suite_lock: &str) -> Option<String> {
    for line in suite_lock.lines() {
        let trimmed = line.trim();
        if let Some(rest) = trimmed.strip_prefix("rust-nightly ")
            && let Some(date) = rest.trim().strip_prefix("nightly-")
            && date.len() >= 10
            && is_valid_date_prefix(&date[..10])
        {
            return Some(date[..10].to_string());
        }
    }
    None
}

// ---------------------------------------------------------------------------
// FLN-STRUCT-044 — Parity Ledger Epoch Freshness
// ---------------------------------------------------------------------------

fn audit_parity_ledger_epoch_freshness(
    root: &Path,
    active_pin_tag: Option<&str>,
    findings: &mut Vec<Finding>,
) {
    let ledger_path = root.join(PARITY_LEDGER_FILE);
    if !ledger_path.is_file() {
        return;
    }
    let Some(pin_tag) = active_pin_tag else {
        findings.push(Finding {
            code: "FLN-STRUCT-044",
            path: PARITY_LEDGER_FILE.to_string(),
            detail: "cannot verify parity ledger epoch freshness: SUITE.lock lacks a `reference leanprover/lean4 tag=...` row".to_string(),
        });
        return;
    };
    let Ok(text) = fs::read_to_string(&ledger_path) else {
        findings.push(Finding {
            code: "FLN-STRUCT-044",
            path: PARITY_LEDGER_FILE.to_string(),
            detail: "cannot read ci/PARITY_LEDGER.txt for epoch freshness audit".to_string(),
        });
        return;
    };

    for (idx, raw_line) in text.lines().enumerate() {
        let line_no = idx + 1;
        let line = raw_line.trim();
        if !line.starts_with("row ") {
            continue;
        }
        let fields: Vec<&str> = line.split('|').map(str::trim).collect();
        if fields.len() != 12 {
            findings.push(Finding {
                code: "FLN-STRUCT-044",
                path: format!("{PARITY_LEDGER_FILE}:{line_no}"),
                detail: format!(
                    "malformed parity ledger row (expected 12 `|`-separated fields, found {})",
                    fields.len()
                ),
            });
            continue;
        }
        let symbol = fields[1];
        let freshness = fields[11];
        for version_token in extract_lean_version_tokens(freshness) {
            if !version_matches_pin(&version_token, pin_tag) {
                findings.push(Finding {
                    code: "FLN-STRUCT-044",
                    path: format!("{PARITY_LEDGER_FILE}:{line_no}"),
                    detail: format!(
                        "parity ledger row `{symbol}` freshness `{freshness}` cites stale Lean \
                         epoch `{version_token}` while SUITE.lock pins `{pin_tag}`"
                    ),
                });
            }
        }
    }
}

/// Extract version tokens of the form `v<major>.<minor>` or `v<major>.<minor>.<patch>`
/// (preceded by start-of-string or a non-alphanumeric separator like `-`).
fn extract_lean_version_tokens(freshness: &str) -> Vec<String> {
    let bytes = freshness.as_bytes();
    let mut out = Vec::new();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'v'
            && (i == 0 || !bytes[i - 1].is_ascii_alphanumeric())
            && i + 1 < bytes.len()
            && bytes[i + 1].is_ascii_digit()
        {
            let start = i;
            i += 1;
            let mut dots = 0usize;
            while i < bytes.len() {
                if bytes[i].is_ascii_digit() {
                    i += 1;
                } else if bytes[i] == b'.'
                    && dots < 2
                    && i + 1 < bytes.len()
                    && bytes[i + 1].is_ascii_digit()
                {
                    dots += 1;
                    i += 1;
                } else {
                    break;
                }
            }
            if dots >= 1 {
                out.push(freshness[start..i].to_string());
            }
        } else {
            i += 1;
        }
    }
    out
}

fn version_matches_pin(token: &str, pin_tag: &str) -> bool {
    if token == pin_tag {
        return true;
    }
    // Allow `v4.36` shorthand only if pin is `v4.36.0` (exact major.minor match).
    if let Some(rest) = pin_tag.strip_prefix(token)
        && rest.starts_with('.')
    {
        return true;
    }
    false
}

// ---------------------------------------------------------------------------
// FLN-STRUCT-045 — No Closed-Bead Stub Owners in KERNEL_CONTRACT.md
// ---------------------------------------------------------------------------

struct Struct045Waiver {
    legacy_owner: String,
    replacement_bead: String,
    max_legacy_stubs: usize,
    expires_utc: String,
}

fn parse_struct_045_waiver(root: &Path) -> Result<Option<Struct045Waiver>, String> {
    let path = root.join(STRUCT_045_WAIVER_FILE);
    if !path.is_file() {
        return Ok(None);
    }
    let text = fs::read_to_string(&path)
        .map_err(|e| format!("cannot read {STRUCT_045_WAIVER_FILE}: {e}"))?;
    let mut schema_ok = false;
    let mut legacy_owner = None;
    let mut replacement_bead = None;
    let mut max_legacy_stubs = None;
    let mut expires_utc = None;
    for raw in text.lines() {
        let line = raw.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        if line == "schema fln-struct-045-waiver/1" {
            schema_ok = true;
        } else if let Some(v) = line.strip_prefix("legacy_owner ") {
            legacy_owner = Some(v.trim().to_string());
        } else if let Some(v) = line.strip_prefix("replacement_bead ") {
            replacement_bead = Some(v.trim().to_string());
        } else if let Some(v) = line.strip_prefix("max_legacy_stubs ") {
            max_legacy_stubs = v.trim().parse::<usize>().ok();
        } else if let Some(v) = line.strip_prefix("expires_utc ") {
            expires_utc = Some(v.trim().to_string());
        }
    }
    if !schema_ok {
        return Err(format!(
            "{STRUCT_045_WAIVER_FILE}: missing schema fln-struct-045-waiver/1"
        ));
    }
    let Some(legacy_owner) = legacy_owner else {
        return Err(format!("{STRUCT_045_WAIVER_FILE}: missing legacy_owner"));
    };
    let Some(replacement_bead) = replacement_bead else {
        return Err(format!(
            "{STRUCT_045_WAIVER_FILE}: missing replacement_bead"
        ));
    };
    let Some(max_legacy_stubs) = max_legacy_stubs else {
        return Err(format!(
            "{STRUCT_045_WAIVER_FILE}: missing valid max_legacy_stubs"
        ));
    };
    let Some(expires_utc) = expires_utc else {
        return Err(format!("{STRUCT_045_WAIVER_FILE}: missing expires_utc"));
    };
    validate_rfc3339_utc(&expires_utc)?;
    Ok(Some(Struct045Waiver {
        legacy_owner,
        replacement_bead,
        max_legacy_stubs,
        expires_utc,
    }))
}

fn audit_kernel_contract_stub_owners(
    root: &Path,
    as_of_utc: Option<&str>,
    findings: &mut Vec<Finding>,
) {
    let contract_path = root.join(KERNEL_CONTRACT_FILE);
    let beads_path = root.join(BEADS_ISSUES_FILE);
    if !contract_path.is_file() || !beads_path.is_file() {
        return;
    }
    let Ok(contract_text) = fs::read_to_string(&contract_path) else {
        findings.push(Finding {
            code: "FLN-STRUCT-045",
            path: KERNEL_CONTRACT_FILE.to_string(),
            detail: "cannot read KERNEL_CONTRACT.md".to_string(),
        });
        return;
    };
    let Ok(beads_text) = fs::read_to_string(&beads_path) else {
        findings.push(Finding {
            code: "FLN-STRUCT-045",
            path: BEADS_ISSUES_FILE.to_string(),
            detail: "cannot read .beads/issues.jsonl for KERNEL_CONTRACT stub join".to_string(),
        });
        return;
    };

    let bead_statuses = parse_bead_statuses_jsonl(&beads_text);
    let waiver = match parse_struct_045_waiver(root) {
        Ok(w) => w,
        Err(detail) => {
            findings.push(Finding {
                code: "FLN-STRUCT-045",
                path: STRUCT_045_WAIVER_FILE.to_string(),
                detail,
            });
            None
        }
    };

    // Validate waiver liveness if present (open replacement bead + unexpired under --as-of).
    // A retired waiver (`max_legacy_stubs == 0`) waives zero stubs (active_waiver = None)
    // and remains clean after replacement_bead closes or past expires_utc, while any
    // re-introduced closed-bead stub fails FLN-STRUCT-045 immediately.
    let active_waiver = waiver.as_ref().and_then(|w| {
        if w.max_legacy_stubs == 0 {
            return None;
        }
        let repl_status = bead_statuses.get(&w.replacement_bead).map(String::as_str);
        if !matches!(repl_status, Some("open" | "in_progress")) {
            findings.push(Finding {
                code: "FLN-STRUCT-045",
                path: STRUCT_045_WAIVER_FILE.to_string(),
                detail: format!(
                    "transition waiver replacement bead `{}` is `{}` (must remain open/in_progress while legacy `{}` stubs exist)",
                    w.replacement_bead,
                    repl_status.unwrap_or("missing"),
                    w.legacy_owner
                ),
            });
            return None;
        }
        if let Some(as_of) = as_of_utc
            && as_of >= w.expires_utc.as_str()
        {
            findings.push(Finding {
                code: "FLN-STRUCT-045",
                path: STRUCT_045_WAIVER_FILE.to_string(),
                detail: format!(
                    "transition waiver for `{}` expired at `{}` (as-of `{as_of}`)",
                    w.legacy_owner, w.expires_utc
                ),
            });
            return None;
        }
        Some(w)
    });

    let mut waived_legacy_count = 0usize;
    for (idx, raw_line) in contract_text.lines().enumerate() {
        let line_no = idx + 1;
        let trimmed = raw_line.trim();
        let Some(rest) = trimmed.strip_prefix("fixtures:") else {
            continue;
        };
        let rest = rest.trim();
        let Some(after_stub) = rest.strip_prefix("stub ") else {
            continue;
        };
        for token in after_stub.split_whitespace() {
            let Some(owner_raw) = token.strip_prefix("owner=") else {
                continue;
            };
            let owner = owner_raw.trim_end_matches([',', ';', ')', '.']);
            if owner.is_empty() || owner.starts_with('<') {
                continue;
            }
            let status = bead_statuses.get(owner).map(String::as_str);
            if matches!(status, Some("open" | "in_progress")) {
                continue;
            }
            if let Some(w) = active_waiver
                && owner == w.legacy_owner
            {
                waived_legacy_count += 1;
                continue;
            }
            findings.push(Finding {
                code: "FLN-STRUCT-045",
                path: format!("{KERNEL_CONTRACT_FILE}:{line_no}"),
                detail: format!(
                    "KERNEL_CONTRACT.md cites `fixtures: stub owner={owner}`, but bead `{owner}` \
                     has status `{}` in .beads/issues.jsonl (stub owners must be live open/in_progress beads)",
                    status.unwrap_or("missing")
                ),
            });
        }
    }

    if let Some(w) = active_waiver
        && waived_legacy_count > w.max_legacy_stubs
    {
        findings.push(Finding {
            code: "FLN-STRUCT-045",
            path: KERNEL_CONTRACT_FILE.to_string(),
            detail: format!(
                "legacy `{}` stub count ({waived_legacy_count}) exceeded non-increasing waiver \
                 ceiling ({})",
                w.legacy_owner, w.max_legacy_stubs
            ),
        });
    }
}

/// Zero-dependency JSONL scanner extracting top-level `"id"` and `"status"` string fields.
fn parse_bead_statuses_jsonl(jsonl: &str) -> BTreeMap<String, String> {
    let mut map = BTreeMap::new();
    for line in jsonl.lines() {
        let trimmed = line.trim();
        if !trimmed.starts_with('{') {
            continue;
        }
        if let (Some(id), Some(status)) = (
            extract_json_string_field(trimmed, "id"),
            extract_json_string_field(trimmed, "status"),
        ) {
            map.insert(id, status);
        }
    }
    map
}

// ---------------------------------------------------------------------------
// FLN-STRUCT-046 — Convergence Governance Expiry (Deterministic, Zero SystemTime)
// ---------------------------------------------------------------------------

fn audit_convergence_governance_expiry(
    root: &Path,
    suite_nightly_date: Option<&str>,
    as_of_utc: Option<&str>,
    findings: &mut Vec<Finding>,
) {
    let policy_path = root.join(CONVERGENCE_POLICY_FILE);
    if !policy_path.is_file() {
        return;
    }
    let Ok(text) = fs::read_to_string(&policy_path) else {
        findings.push(Finding {
            code: "FLN-STRUCT-046",
            path: CONVERGENCE_POLICY_FILE.to_string(),
            detail: "cannot read ci/CONVERGENCE_GOVERNANCE_POLICY.json".to_string(),
        });
        return;
    };

    let Some(policy_version) = extract_json_string_field(&text, "policy_version") else {
        findings.push(Finding {
            code: "FLN-STRUCT-046",
            path: CONVERGENCE_POLICY_FILE.to_string(),
            detail: "missing string field `policy_version`".to_string(),
        });
        return;
    };
    let Some(next_review) = extract_json_string_field(&text, "next_review") else {
        findings.push(Finding {
            code: "FLN-STRUCT-046",
            path: CONVERGENCE_POLICY_FILE.to_string(),
            detail: "missing string field `review.next_review`".to_string(),
        });
        return;
    };
    if let Err(err) = validate_rfc3339_utc(&next_review) {
        findings.push(Finding {
            code: "FLN-STRUCT-046",
            path: CONVERGENCE_POLICY_FILE.to_string(),
            detail: format!("invalid `review.next_review`: {err}"),
        });
        return;
    }

    let next_review_date = &next_review[..10];
    // (a) Structural monotonicity against `policy_version` date prefix.
    if policy_version.len() >= 10 && is_valid_date_prefix(&policy_version[..10]) {
        let policy_date = &policy_version[..10];
        if next_review_date <= policy_date {
            findings.push(Finding {
                code: "FLN-STRUCT-046",
                path: CONVERGENCE_POLICY_FILE.to_string(),
                detail: format!(
                    "convergence governance review.next_review `{next_review}` is not strictly \
                     after policy_version date `{policy_date}`"
                ),
            });
        }
    }
    // (b) Structural monotonicity against active SUITE.lock nightly pin date.
    if let Some(pin_date) = suite_nightly_date
        && next_review_date < pin_date
    {
        findings.push(Finding {
            code: "FLN-STRUCT-046",
            path: CONVERGENCE_POLICY_FILE.to_string(),
            detail: format!(
                "convergence governance review.next_review `{next_review}` precedes SUITE.lock \
                 nightly pin date `{pin_date}`"
            ),
        });
    }
    // (c) Deterministic explicit clock check (`--as-of <RFC3339>` / `FLN_STRUCT_AS_OF`).
    if let Some(as_of) = as_of_utc
        && next_review.as_str() <= as_of
    {
        findings.push(Finding {
            code: "FLN-STRUCT-046",
            path: CONVERGENCE_POLICY_FILE.to_string(),
            detail: format!(
                "convergence governance review.next_review `{next_review}` expired on or before \
                 as-of `{as_of}`"
            ),
        });
    }
}

// ---------------------------------------------------------------------------
// FLN-STRUCT-047 — Benchmark / Baseline Disclosure Reconciliation
// ---------------------------------------------------------------------------

fn audit_benchmark_baseline_disclosure(root: &Path, findings: &mut Vec<Finding>) {
    let readme_path = root.join(README_FILE);
    if !readme_path.is_file() {
        return;
    }
    let Ok(readme_text) = fs::read_to_string(&readme_path) else {
        return;
    };

    // Collect committed PG-1 baseline JSON files on disk.
    let mut committed_baselines = Vec::new();
    let baseline_dir = root.join(PG1_BASELINE_DIR);
    if let Ok(entries) = fs::read_dir(&baseline_dir) {
        for entry in entries.flatten() {
            let path = entry.path();
            if path.is_file()
                && path.extension().is_some_and(|ext| ext == "json")
                && let Some(name) = path.file_name().and_then(|n| n.to_str())
            {
                committed_baselines.push(format!("{PG1_BASELINE_DIR}/{name}"));
            }
        }
    }
    committed_baselines.sort();

    // Collect `[[bench]]` targets across workspace crate manifests.
    let mut cargo_bench_targets = Vec::new();
    if let Ok(crates) = fs::read_dir(root.join("crates")) {
        for entry in crates.flatten() {
            let manifest = entry.path().join("Cargo.toml");
            if let Ok(text) = fs::read_to_string(&manifest)
                && text.lines().any(|l| l.trim() == "[[bench]]")
                && let Some(name) = entry.file_name().to_str()
            {
                cargo_bench_targets.push(format!("crates/{name}/Cargo.toml"));
            }
        }
    }
    cargo_bench_targets.sort();

    if !committed_baselines.is_empty() {
        for (idx, line) in readme_text.lines().enumerate() {
            let lower = line.to_ascii_lowercase();
            if lower.contains("0 committed baselines") {
                // Unqualified "0 committed baselines" without disclosing the committed
                // `pg1_baseline/` artifacts contradicts checked-in evidence!
                let disclosed = line.contains("pg1_baseline/")
                    || committed_baselines
                        .iter()
                        .any(|b| line.contains(b.as_str()));
                if !disclosed {
                    findings.push(Finding {
                        code: "FLN-STRUCT-047",
                        path: format!("{README_FILE}:{}", idx + 1),
                        detail: format!(
                            "README.md claims `0 committed baselines` without disclosing {} \
                             committed baseline file(s) on disk ({})",
                            committed_baselines.len(),
                            committed_baselines.join(", ")
                        ),
                    });
                }
            }
        }
    }

    if !cargo_bench_targets.is_empty() {
        for (idx, line) in readme_text.lines().enumerate() {
            let lower = line.to_ascii_lowercase();
            if lower.contains("0 bench targets") {
                findings.push(Finding {
                    code: "FLN-STRUCT-047",
                    path: format!("{README_FILE}:{}", idx + 1),
                    detail: format!(
                        "README.md claims `0 bench targets` while {} Cargo `[[bench]]` target(s) \
                         exist ({})",
                        cargo_bench_targets.len(),
                        cargo_bench_targets.join(", ")
                    ),
                });
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Minimal std-only JSON string field extractor (handles escape sequences)
// ---------------------------------------------------------------------------

fn extract_json_string_field(json: &str, key: &str) -> Option<String> {
    let bytes = json.as_bytes();
    let needle = format!("\"{key}\"");
    let mut pos = 0usize;
    while pos < bytes.len() {
        // Scan string literals properly so we never match inside another string value.
        if bytes[pos] == b'"' {
            let start = pos;
            pos += 1;
            while pos < bytes.len() {
                if bytes[pos] == b'\\' {
                    pos = (pos + 2).min(bytes.len());
                } else if bytes[pos] == b'"' {
                    pos += 1;
                    break;
                } else {
                    pos += 1;
                }
            }
            if json[start..pos] == needle {
                // Skip whitespace, expect `:`, skip whitespace, expect `"`.
                let mut cur = pos;
                while cur < bytes.len() && bytes[cur].is_ascii_whitespace() {
                    cur += 1;
                }
                if cur < bytes.len() && bytes[cur] == b':' {
                    cur += 1;
                    while cur < bytes.len() && bytes[cur].is_ascii_whitespace() {
                        cur += 1;
                    }
                    if cur < bytes.len() && bytes[cur] == b'"' {
                        return parse_json_string_at(json, cur).map(|(val, _)| val);
                    }
                }
            }
        } else {
            pos += 1;
        }
    }
    None
}

fn parse_json_string_at(json: &str, quote_start: usize) -> Option<(String, usize)> {
    let bytes = json.as_bytes();
    if bytes.get(quote_start).copied() != Some(b'"') {
        return None;
    }
    let mut out = String::new();
    let mut i = quote_start + 1;
    while i < bytes.len() {
        match bytes[i] {
            b'"' => return Some((out, i + 1)),
            b'\\' => {
                i += 1;
                let esc = *bytes.get(i)?;
                match esc {
                    b'"' => out.push('"'),
                    b'\\' => out.push('\\'),
                    b'/' => out.push('/'),
                    b'n' => out.push('\n'),
                    b'r' => out.push('\r'),
                    b't' => out.push('\t'),
                    _ => out.push(esc as char),
                }
                i += 1;
            }
            _ => {
                let ch = json[i..].chars().next()?;
                out.push(ch);
                i += ch.len_utf8();
            }
        }
    }
    None
}
