//! Real `fln cache` CLI backed by `fln_ledger::DiskCasStore` (§13.1, §13.5, FL-INV-05).

use crate::{MultiplexerOutput, UsageError, read_bounded};
use fln_core::mode::Mode;
use fln_hash::domain::Digest;
use fln_ledger::{
    CasCandidate, DiskCasStore, DiskCasView, Epoch, LedgerError, LedgerLimits, LedgerPlane,
    RetentionTier, ValidationEvidence,
};
use fln_server::json_string;
use std::collections::BTreeMap;
use std::ffi::OsString;
use std::path::{Path, PathBuf};

// /2: `stats` and `verify` report `stagingFiles` (left in place) instead of `sweptStagingFiles`,
// because they no longer write, and `clear` reports the blob files and bytes it reclaimed.
const CACHE_SCHEMA: &str = "fln.cache/2";
const DEFAULT_MAX_BYTES: usize = 64 * 1024 * 1024;
const DEFAULT_CACHE_DIR_NAME: &str = ".fln-cache";

pub(crate) const CACHE_USAGE: &str = concat!(
    "Usage:\n",
    "  fln cache stats [--dir DIR] [--max-bytes BYTES] [--json]\n",
    "  fln cache inspect [--dir DIR] [--hash HEX] [--max-bytes BYTES] [--json]\n",
    "  fln cache put [--dir DIR] [--plane source|language|build|service|trust] [--tier t0|t1|t2|t3|t4] [--epoch N] [--validator ID] [--receipt-digest HEX] [--max-bytes BYTES] [--json] FILE\n",
    "  fln cache verify [--dir DIR] [--max-bytes BYTES] [--json]\n",
    "  fln cache clear [--dir DIR] [--budget BYTES] [--plane source|language|build|service|trust] [--max-bytes BYTES] [--json]\n",
    "\n",
    "Backed by fln-ledger crash-safe DiskCasStore (FL-INV-05 content-addressed verification,\n",
    "five-plane T0..T4 retention; T0 trusted roots are never evicted by `clear`, which deletes\n",
    "the blob files of the entries it evicts). `stats`, `inspect` and `verify` only read: they\n",
    "create nothing and never wait for a writer. `put` and `clear` take the store's writer lock.\n",
    "Default cache directory: $FLN_CACHE_DIR or ./.fln-cache.\n",
);

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum CacheSubcommand {
    Help,
    Stats {
        dir: Option<PathBuf>,
        max_bytes: usize,
        json: bool,
    },
    Inspect {
        dir: Option<PathBuf>,
        hash: Option<String>,
        max_bytes: usize,
        json: bool,
    },
    Put {
        dir: Option<PathBuf>,
        file: PathBuf,
        plane: LedgerPlane,
        tier: RetentionTier,
        epoch: u64,
        validator: String,
        receipt_digest: Option<String>,
        max_bytes: usize,
        json: bool,
    },
    Verify {
        dir: Option<PathBuf>,
        max_bytes: usize,
        json: bool,
    },
    Clear {
        dir: Option<PathBuf>,
        budget_bytes: u64,
        plane: Option<LedgerPlane>,
        max_bytes: usize,
        json: bool,
    },
}

fn parse_plane(raw: &str) -> Result<LedgerPlane, UsageError> {
    match raw {
        "trust" => Ok(LedgerPlane::Trust),
        "language" => Ok(LedgerPlane::Language),
        "source" => Ok(LedgerPlane::Source),
        "build" => Ok(LedgerPlane::Build),
        "service" => Ok(LedgerPlane::Service),
        _ => Err(UsageError(format!(
            "unknown --plane `{raw}`; expected trust, language, source, build, or service"
        ))),
    }
}

fn plane_label(plane: LedgerPlane) -> &'static str {
    match plane {
        LedgerPlane::Trust => "trust",
        LedgerPlane::Language => "language",
        LedgerPlane::Source => "source",
        LedgerPlane::Build => "build",
        LedgerPlane::Service => "service",
    }
}

fn parse_tier(raw: &str) -> Result<RetentionTier, UsageError> {
    match raw {
        "t0" | "T0" => Ok(RetentionTier::T0TrustedRoot),
        "t1" | "T1" => Ok(RetentionTier::T1ExpensiveReusable),
        "t2" | "T2" => Ok(RetentionTier::T2Interactive),
        "t3" | "T3" => Ok(RetentionTier::T3Speculative),
        "t4" | "T4" => Ok(RetentionTier::T4Observational),
        _ => Err(UsageError(format!(
            "unknown --tier `{raw}`; expected t0, t1, t2, t3, or t4"
        ))),
    }
}

fn tier_label(tier: RetentionTier) -> &'static str {
    match tier {
        RetentionTier::T0TrustedRoot => "T0",
        RetentionTier::T1ExpensiveReusable => "T1",
        RetentionTier::T2Interactive => "T2",
        RetentionTier::T3Speculative => "T3",
        RetentionTier::T4Observational => "T4",
    }
}

fn parse_digest_hex(raw: &str) -> Result<Digest, String> {
    let hex = raw.trim();
    if hex.len() != 64 {
        return Err(format!(
            "expected 64 lowercase/uppercase hex characters for BLAKE3 digest, got {} chars",
            hex.len()
        ));
    }
    let mut bytes = [0u8; 32];
    let raw_bytes = hex.as_bytes();
    for (idx, slot) in bytes.iter_mut().enumerate() {
        let hi = hex_nibble(raw_bytes[idx * 2])
            .ok_or_else(|| format!("invalid hex character in digest `{raw}`"))?;
        let lo = hex_nibble(raw_bytes[idx * 2 + 1])
            .ok_or_else(|| format!("invalid hex character in digest `{raw}`"))?;
        *slot = (hi << 4) | lo;
    }
    Ok(Digest(bytes))
}

fn hex_nibble(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        b'A'..=b'F' => Some(b - b'A' + 10),
        _ => None,
    }
}

fn parse_usize_flag(value: &OsString, flag: &str) -> Result<usize, UsageError> {
    let text = value
        .to_str()
        .ok_or_else(|| UsageError(format!("{flag} must be valid UTF-8")))?;
    text.parse::<usize>().map_err(|_| {
        UsageError(format!(
            "{flag} requires a non-negative integer, got `{text}`"
        ))
    })
}

fn parse_u64_flag(value: &OsString, flag: &str) -> Result<u64, UsageError> {
    let text = value
        .to_str()
        .ok_or_else(|| UsageError(format!("{flag} must be valid UTF-8")))?;
    text.parse::<u64>().map_err(|_| {
        UsageError(format!(
            "{flag} requires a non-negative integer, got `{text}`"
        ))
    })
}

fn take_flag_value(
    flag: &str,
    arg: &OsString,
    rest: &mut std::vec::IntoIter<OsString>,
) -> Result<Option<OsString>, UsageError> {
    let Some(text) = arg.to_str() else {
        return Ok(None);
    };
    if text == flag {
        let v = rest
            .next()
            .ok_or_else(|| UsageError(format!("{flag} requires a value")))?;
        Ok(Some(v))
    } else if let Some(val) = text.strip_prefix(flag).and_then(|s| s.strip_prefix('=')) {
        Ok(Some(OsString::from(val)))
    } else {
        Ok(None)
    }
}

pub(crate) fn parse(arguments: Vec<OsString>) -> Result<CacheSubcommand, UsageError> {
    let mut iter = arguments.into_iter();
    let Some(first) = iter.next() else {
        return Err(UsageError(
            "cache requires a subcommand: stats, inspect, put, verify, or clear".to_owned(),
        ));
    };
    if first == "--help" || first == "-h" || first == "help" {
        return Ok(CacheSubcommand::Help);
    }
    let sub = first.to_string_lossy().into_owned();
    let mut dir: Option<PathBuf> = None;
    let mut hash: Option<String> = None;
    let mut plane: Option<LedgerPlane> = None;
    let mut tier: Option<RetentionTier> = None;
    let mut epoch: u64 = 1;
    let mut validator = "fln-cli".to_owned();
    let mut receipt_digest: Option<String> = None;
    let mut budget_bytes: u64 = 0;
    let mut max_bytes: usize = DEFAULT_MAX_BYTES;
    let mut json = false;
    let mut positional: Vec<PathBuf> = Vec::new();
    let mut options = true;

    while let Some(arg) = iter.next() {
        if options && arg == "--" {
            options = false;
            continue;
        }
        if options && (arg == "--help" || arg == "-h") {
            return Ok(CacheSubcommand::Help);
        }
        if options && arg == "--json" {
            json = true;
            continue;
        }
        if options {
            if let Some(v) = take_flag_value("--dir", &arg, &mut iter)? {
                dir = Some(PathBuf::from(v));
                continue;
            }
            if let Some(v) = take_flag_value("--max-bytes", &arg, &mut iter)? {
                max_bytes = parse_usize_flag(&v, "--max-bytes")?;
                if max_bytes == 0 {
                    return Err(UsageError("--max-bytes must be positive".to_owned()));
                }
                continue;
            }
            if sub == "inspect"
                && let Some(v) = take_flag_value("--hash", &arg, &mut iter)?
            {
                hash = Some(v.to_string_lossy().into_owned());
                continue;
            }
            if (sub == "put" || sub == "clear")
                && let Some(v) = take_flag_value("--plane", &arg, &mut iter)?
            {
                plane = Some(parse_plane(&v.to_string_lossy())?);
                continue;
            }
            if sub == "put" {
                if let Some(v) = take_flag_value("--tier", &arg, &mut iter)? {
                    tier = Some(parse_tier(&v.to_string_lossy())?);
                    continue;
                }
                if let Some(v) = take_flag_value("--epoch", &arg, &mut iter)? {
                    epoch = parse_u64_flag(&v, "--epoch")?;
                    continue;
                }
                if let Some(v) = take_flag_value("--validator", &arg, &mut iter)? {
                    validator = v.to_string_lossy().into_owned();
                    continue;
                }
                if let Some(v) = take_flag_value("--receipt-digest", &arg, &mut iter)? {
                    receipt_digest = Some(v.to_string_lossy().into_owned());
                    continue;
                }
            }
            if sub == "clear"
                && let Some(v) = take_flag_value("--budget", &arg, &mut iter)?
            {
                budget_bytes = parse_u64_flag(&v, "--budget")?;
                continue;
            }
            if arg.as_encoded_bytes().first() == Some(&b'-') {
                return Err(UsageError(format!(
                    "unknown option `{}` for `fln cache {sub}`",
                    arg.to_string_lossy()
                )));
            }
        }
        positional.push(PathBuf::from(arg));
    }

    match sub.as_str() {
        "stats" => {
            if !positional.is_empty() {
                return Err(UsageError(
                    "fln cache stats does not take positional arguments (use --dir DIR)".to_owned(),
                ));
            }
            Ok(CacheSubcommand::Stats {
                dir,
                max_bytes,
                json,
            })
        }
        "inspect" => {
            if !positional.is_empty() {
                return Err(UsageError(
                    "fln cache inspect does not take positional arguments (use --dir DIR / --hash HEX)"
                        .to_owned(),
                ));
            }
            Ok(CacheSubcommand::Inspect {
                dir,
                hash,
                max_bytes,
                json,
            })
        }
        "put" => {
            if positional.len() != 1 {
                return Err(UsageError(
                    "fln cache put requires exactly one FILE argument".to_owned(),
                ));
            }
            Ok(CacheSubcommand::Put {
                dir,
                file: positional.remove(0),
                plane: plane.unwrap_or(LedgerPlane::Build),
                tier: tier.unwrap_or(RetentionTier::T1ExpensiveReusable),
                epoch,
                validator,
                receipt_digest,
                max_bytes,
                json,
            })
        }
        "verify" => {
            if !positional.is_empty() {
                return Err(UsageError(
                    "fln cache verify does not take positional arguments (use --dir DIR)"
                        .to_owned(),
                ));
            }
            Ok(CacheSubcommand::Verify {
                dir,
                max_bytes,
                json,
            })
        }
        "clear" => {
            if !positional.is_empty() {
                return Err(UsageError(
                    "fln cache clear does not take positional arguments (use --dir DIR)".to_owned(),
                ));
            }
            Ok(CacheSubcommand::Clear {
                dir,
                budget_bytes,
                plane,
                max_bytes,
                json,
            })
        }
        _ => Err(UsageError(format!(
            "unknown cache subcommand `{sub}`; expected stats, inspect, put, verify, or clear"
        ))),
    }
}

fn resolve_cache_dir(dir: Option<PathBuf>) -> Result<PathBuf, String> {
    if let Some(d) = dir {
        return Ok(d);
    }
    if let Some(env_dir) = std::env::var_os("FLN_CACHE_DIR")
        && !env_dir.is_empty()
    {
        return Ok(PathBuf::from(env_dir));
    }
    std::env::current_dir()
        .map(|cwd| cwd.join(DEFAULT_CACHE_DIR_NAME))
        .map_err(|e| format!("cannot determine current directory: {e}"))
}

fn cache_error(action: &str, class: &str, detail: &str, code: u8, json: bool) -> MultiplexerOutput {
    if json {
        let out = format!(
            "{{\"schema\":{},\"action\":{},\"outcome\":\"failed\",\"class\":{},\"detail\":{}}}\n",
            json_string(CACHE_SCHEMA),
            json_string(action),
            json_string(class),
            json_string(detail),
        );
        MultiplexerOutput {
            stdout: out,
            stderr: String::new(),
            exit_code: code,
        }
    } else {
        MultiplexerOutput::failure(format!("fln cache {action}: {class}: {detail}\n"), code)
    }
}

fn ledger_err_to_output(action: &str, err: LedgerError, json: bool) -> MultiplexerOutput {
    let (class, code) = match err {
        LedgerError::Inconclusive(_) => ("inconclusive", 3),
        LedgerError::HashMismatch { .. } => ("hash-mismatch", 1),
        LedgerError::ValidationRejected(_) => ("validation-rejected", 1),
        LedgerError::StaleGeneration { .. } => ("stale-generation", 1),
        LedgerError::Io(_) => ("io", 1),
        LedgerError::Encoding(_) | LedgerError::UnsupportedVersion(_) | LedgerError::Canon(_) => {
            ("corrupt-manifest", 1)
        }
        LedgerError::MissingDependency(_) => ("missing-dependency", 1),
        LedgerError::DuplicateRecord(_) => ("duplicate-record", 1),
    };
    cache_error(action, class, &err.to_string(), code, json)
}

fn limits(max_bytes: usize) -> LedgerLimits {
    LedgerLimits {
        max_bytes,
        ..LedgerLimits::default()
    }
}

/// The writer path, for `put` and `clear`: creates the store, takes its writer lock and sweeps
/// leftovers of interrupted writes.
fn open_store(dir: &Path, max_bytes: usize) -> Result<DiskCasStore, LedgerError> {
    DiskCasStore::open_and_recover(dir, limits(max_bytes))
}

/// The reader path, for `stats`, `inspect` and `verify`: changes nothing on disk.
fn open_view(dir: &Path, max_bytes: usize) -> Result<DiskCasView, LedgerError> {
    DiskCasView::open_read_only(dir, limits(max_bytes))
}

pub(crate) fn run(command: CacheSubcommand) -> MultiplexerOutput {
    match command {
        CacheSubcommand::Help => MultiplexerOutput::success(CACHE_USAGE.to_owned()),
        CacheSubcommand::Stats {
            dir,
            max_bytes,
            json,
        } => run_stats(dir, max_bytes, json),
        CacheSubcommand::Inspect {
            dir,
            hash,
            max_bytes,
            json,
        } => run_inspect(dir, hash, max_bytes, json),
        CacheSubcommand::Put {
            dir,
            file,
            plane,
            tier,
            epoch,
            validator,
            receipt_digest,
            max_bytes,
            json,
        } => run_put(
            dir,
            file,
            plane,
            tier,
            epoch,
            validator,
            receipt_digest,
            max_bytes,
            json,
        ),
        CacheSubcommand::Verify {
            dir,
            max_bytes,
            json,
        } => run_verify(dir, max_bytes, json),
        CacheSubcommand::Clear {
            dir,
            budget_bytes,
            plane,
            max_bytes,
            json,
        } => run_clear(dir, budget_bytes, plane, max_bytes, json),
    }
}

fn run_stats(dir: Option<PathBuf>, max_bytes: usize, json: bool) -> MultiplexerOutput {
    let root = match resolve_cache_dir(dir) {
        Ok(r) => r,
        Err(e) => return cache_error("stats", "io", &e, 1, json),
    };
    let disk = match open_view(&root, max_bytes) {
        Ok(d) => d,
        Err(e) => return ledger_err_to_output("stats", e, json),
    };
    let store = disk.store();
    let mut by_plane: BTreeMap<&'static str, (usize, u64)> = BTreeMap::new();
    let mut by_tier: BTreeMap<&'static str, (usize, u64)> = BTreeMap::new();
    for obj in store.objects().values() {
        let p = by_plane.entry(plane_label(obj.plane)).or_insert((0, 0));
        p.0 += 1;
        p.1 = p.1.saturating_add(obj.entry.size_bytes);
        let t = by_tier.entry(tier_label(obj.retention)).or_insert((0, 0));
        t.0 += 1;
        t.1 = t.1.saturating_add(obj.entry.size_bytes);
    }
    let total_entries = store.len().max(1) as f64;
    let contention_prob = ((store.quarantine_records().len() + disk.staging_files()) as f64
        / total_entries)
        .clamp(0.0, 1.0);
    let calibration_score = if store.quarantine_records().is_empty() {
        0.98
    } else {
        0.70
    };
    let policy_eval = evaluate_cache_policy_decision(
        fln_ledger::decision_contracts::PolicyMode::Adaptive,
        contention_prob,
        calibration_score,
    );
    if json {
        let planes_json: Vec<String> = by_plane
            .iter()
            .map(|(k, (c, b))| format!("{}:{{\"entries\":{c},\"bytes\":{b}}}", json_string(k)))
            .collect();
        let tiers_json: Vec<String> = by_tier
            .iter()
            .map(|(k, (c, b))| format!("{}:{{\"entries\":{c},\"bytes\":{b}}}", json_string(k)))
            .collect();
        let policy_json = match &policy_eval {
            Ok((outcome, ledger)) => format!(
                "{{\"action\":{},\"fallbackActive\":{},\"evidenceValid\":{}}}",
                json_string(&outcome.action_name),
                outcome.fallback_active,
                ledger.is_valid(),
            ),
            Err(_) => "null".to_owned(),
        };
        let out = format!(
            "{{\"schema\":{},\"action\":\"stats\",\"outcome\":\"ok\",\"dir\":{},\"generation\":{},\"entries\":{},\"totalBytes\":{},\"quarantined\":{},\"stagingFiles\":{},\"byPlane\":{{{}}},\"byTier\":{{{}}},\"decisionPolicy\":{}}}\n",
            json_string(CACHE_SCHEMA),
            json_string(&root.display().to_string()),
            disk.generation(),
            store.len(),
            store.total_bytes(),
            store.quarantine_records().len(),
            disk.staging_files(),
            planes_json.join(","),
            tiers_json.join(","),
            policy_json,
        );
        MultiplexerOutput::success(out)
    } else {
        let mut out = format!(
            "fln cache stats ({})\n  generation: {}\n  entries: {}\n  total bytes: {}\n  quarantined: {}\n  staging files (left for the next writer): {}\n",
            root.display(),
            disk.generation(),
            store.len(),
            store.total_bytes(),
            store.quarantine_records().len(),
            disk.staging_files(),
        );
        if let Ok((outcome, ledger)) = &policy_eval {
            out.push_str(&format!(
                "  decision policy: {} (fallback={}, evidence_valid={})\n",
                outcome.action_name,
                outcome.fallback_active,
                ledger.is_valid(),
            ));
        }
        for (p, (c, b)) in &by_plane {
            out.push_str(&format!("  plane {p}: {c} entries, {b} bytes\n"));
        }
        MultiplexerOutput::success(out)
    }
}

fn run_inspect(
    dir: Option<PathBuf>,
    hash: Option<String>,
    max_bytes: usize,
    json: bool,
) -> MultiplexerOutput {
    let root = match resolve_cache_dir(dir) {
        Ok(r) => r,
        Err(e) => return cache_error("inspect", "io", &e, 1, json),
    };
    let disk = match open_view(&root, max_bytes) {
        Ok(d) => d,
        Err(e) => return ledger_err_to_output("inspect", e, json),
    };
    let store = disk.store();
    if let Some(hex) = hash {
        let digest = match parse_digest_hex(&hex) {
            Ok(d) => d,
            Err(e) => return cache_error("inspect", "usage", &e, 2, json),
        };
        let Some(obj) = store.get(&digest) else {
            return cache_error(
                "inspect",
                "not-found",
                &format!("no verified CAS entry for digest {}", digest.to_hex()),
                1,
                json,
            );
        };
        if json {
            let receipt_json = obj
                .evidence
                .receipt_digest
                .map_or_else(|| "null".to_owned(), |d| json_string(&d.to_hex()));
            let out = format!(
                "{{\"schema\":{},\"action\":\"inspect\",\"outcome\":\"ok\",\"dir\":{},\"entry\":{{\"hash\":{},\"plane\":{},\"tier\":{},\"epoch\":{},\"bytes\":{},\"verified\":{},\"validator\":{},\"receiptDigest\":{receipt_json}}}}}\n",
                json_string(CACHE_SCHEMA),
                json_string(&root.display().to_string()),
                json_string(&obj.entry.hash.to_hex()),
                json_string(plane_label(obj.plane)),
                json_string(tier_label(obj.retention)),
                obj.entry.epoch.0,
                obj.entry.size_bytes,
                obj.entry.verified,
                json_string(&obj.evidence.validator_id),
            );
            return MultiplexerOutput::success(out);
        }
        return MultiplexerOutput::success(format!(
            "digest: {}\nplane: {}\ntier: {}\nepoch: {}\nbytes: {}\nverified: {}\nvalidator: {}\n",
            obj.entry.hash.to_hex(),
            plane_label(obj.plane),
            tier_label(obj.retention),
            obj.entry.epoch.0,
            obj.entry.size_bytes,
            obj.entry.verified,
            obj.evidence.validator_id,
        ));
    }

    if json {
        let entries_json: Vec<String> = store
            .objects()
            .values()
            .map(|obj| {
                let receipt_json = obj
                    .evidence
                    .receipt_digest
                    .map_or_else(|| "null".to_owned(), |d| json_string(&d.to_hex()));
                format!(
                    "{{\"hash\":{},\"plane\":{},\"tier\":{},\"epoch\":{},\"bytes\":{},\"validator\":{},\"receiptDigest\":{receipt_json}}}",
                    json_string(&obj.entry.hash.to_hex()),
                    json_string(plane_label(obj.plane)),
                    json_string(tier_label(obj.retention)),
                    obj.entry.epoch.0,
                    obj.entry.size_bytes,
                    json_string(&obj.evidence.validator_id),
                )
            })
            .collect();
        let quarantine_json: Vec<String> = store
            .quarantine_records()
            .iter()
            .map(|q| {
                let actual = q
                    .actual_hash
                    .map_or_else(|| "null".to_owned(), |d| json_string(&d.to_hex()));
                format!(
                    "{{\"claimedHash\":{},\"actualHash\":{actual},\"reason\":{},\"generation\":{}}}",
                    json_string(&q.claimed_hash.to_hex()),
                    json_string(&q.reason),
                    q.generation,
                )
            })
            .collect();
        let out = format!(
            "{{\"schema\":{},\"action\":\"inspect\",\"outcome\":\"ok\",\"dir\":{},\"generation\":{},\"entries\":[{}],\"quarantine\":[{}]}}\n",
            json_string(CACHE_SCHEMA),
            json_string(&root.display().to_string()),
            disk.generation(),
            entries_json.join(","),
            quarantine_json.join(","),
        );
        MultiplexerOutput::success(out)
    } else {
        let mut out = format!(
            "fln cache inspect ({}, gen {}, {} entries, {} quarantined)\n",
            root.display(),
            disk.generation(),
            store.len(),
            store.quarantine_records().len(),
        );
        for obj in store.objects().values() {
            out.push_str(&format!(
                "  {} plane={} tier={} epoch={} bytes={} validator={}\n",
                obj.entry.hash.to_hex(),
                plane_label(obj.plane),
                tier_label(obj.retention),
                obj.entry.epoch.0,
                obj.entry.size_bytes,
                obj.evidence.validator_id,
            ));
        }
        for q in store.quarantine_records() {
            out.push_str(&format!(
                "  QUARANTINED {} reason={}\n",
                q.claimed_hash.to_hex(),
                q.reason
            ));
        }
        MultiplexerOutput::success(out)
    }
}

#[allow(clippy::too_many_arguments)]
fn run_put(
    dir: Option<PathBuf>,
    file: PathBuf,
    plane: LedgerPlane,
    tier: RetentionTier,
    epoch: u64,
    validator: String,
    receipt_digest: Option<String>,
    max_bytes: usize,
    json: bool,
) -> MultiplexerOutput {
    let root = match resolve_cache_dir(dir) {
        Ok(r) => r,
        Err(e) => return cache_error("put", "io", &e, 1, json),
    };
    let receipt = match receipt_digest {
        Some(hex) => match parse_digest_hex(&hex) {
            Ok(d) => Some(d),
            Err(e) => return cache_error("put", "usage", &e, 2, json),
        },
        None => None,
    };
    let bytes = match read_bounded(&file, max_bytes, "CAS artifact") {
        Ok(b) => b,
        Err(e) => return cache_error("put", e.class(), &e.to_string(), e.exit_code(), json),
    };
    let mut disk = match open_store(&root, max_bytes) {
        Ok(d) => d,
        Err(e) => return ledger_err_to_output("put", e, json),
    };
    let expected_gen = disk.generation();
    let candidate = CasCandidate::from_bytes(plane, tier, Epoch(epoch), Mode::Sound, 1, 0, bytes);
    let entry = match disk.promote_and_commit(candidate, expected_gen, |_cand| {
        Ok(ValidationEvidence {
            validator_id: validator.clone(),
            receipt_digest: receipt,
        })
    }) {
        Ok(e) => e,
        Err(e) => return ledger_err_to_output("put", e, json),
    };
    if json {
        let out = format!(
            "{{\"schema\":{},\"action\":\"put\",\"outcome\":\"ok\",\"dir\":{},\"generation\":{},\"hash\":{},\"plane\":{},\"tier\":{},\"epoch\":{},\"bytes\":{}}}\n",
            json_string(CACHE_SCHEMA),
            json_string(&root.display().to_string()),
            disk.generation(),
            json_string(&entry.hash.to_hex()),
            json_string(plane_label(plane)),
            json_string(tier_label(tier)),
            entry.epoch.0,
            entry.size_bytes,
        );
        MultiplexerOutput::success(out)
    } else {
        MultiplexerOutput::success(format!(
            "stored {} ({} bytes, plane={}, tier={}, gen={})\n",
            entry.hash.to_hex(),
            entry.size_bytes,
            plane_label(plane),
            tier_label(tier),
            disk.generation(),
        ))
    }
}

fn run_verify(dir: Option<PathBuf>, max_bytes: usize, json: bool) -> MultiplexerOutput {
    let root = match resolve_cache_dir(dir) {
        Ok(r) => r,
        Err(e) => return cache_error("verify", "io", &e, 1, json),
    };
    let disk = match open_view(&root, max_bytes) {
        Ok(d) => d,
        Err(e) => return ledger_err_to_output("verify", e, json),
    };
    let store = disk.store();
    let quarantined = store.quarantine_records().len();
    let ok = quarantined == 0;
    if json {
        let q_json: Vec<String> = store
            .quarantine_records()
            .iter()
            .map(|q| {
                format!(
                    "{{\"claimedHash\":{},\"reason\":{}}}",
                    json_string(&q.claimed_hash.to_hex()),
                    json_string(&q.reason),
                )
            })
            .collect();
        let out = format!(
            "{{\"schema\":{},\"action\":\"verify\",\"outcome\":{},\"dir\":{},\"generation\":{},\"verifiedEntries\":{},\"totalBytes\":{},\"quarantined\":{},\"stagingFiles\":{},\"quarantine\":[{}]}}\n",
            json_string(CACHE_SCHEMA),
            json_string(if ok { "verified" } else { "corrupted" }),
            json_string(&root.display().to_string()),
            disk.generation(),
            store.len(),
            store.total_bytes(),
            quarantined,
            disk.staging_files(),
            q_json.join(","),
        );
        MultiplexerOutput {
            stdout: out,
            stderr: String::new(),
            exit_code: u8::from(!ok),
        }
    } else if ok {
        MultiplexerOutput::success(format!(
            "fln cache verify: OK ({} verified entries, {} bytes, gen {}, 0 quarantined)\n",
            store.len(),
            store.total_bytes(),
            disk.generation(),
        ))
    } else {
        MultiplexerOutput::failure(
            format!(
                "fln cache verify: FAILED ({} verified entries, {} quarantined corrupt/missing blobs)\n",
                store.len(),
                quarantined,
            ),
            1,
        )
    }
}

fn run_clear(
    dir: Option<PathBuf>,
    budget_bytes: u64,
    plane: Option<LedgerPlane>,
    max_bytes: usize,
    json: bool,
) -> MultiplexerOutput {
    let root = match resolve_cache_dir(dir) {
        Ok(r) => r,
        Err(e) => return cache_error("clear", "io", &e, 1, json),
    };
    let mut disk = match open_store(&root, max_bytes) {
        Ok(d) => d,
        Err(e) => return ledger_err_to_output("clear", e, json),
    };
    let (evicted, retained_bytes, protected_t0_bytes) = if let Some(p) = plane {
        let evicted = disk.store_mut().evict_plane(p);
        let retained_bytes = disk.store().total_bytes();
        let protected_t0_bytes = disk
            .store()
            .objects()
            .values()
            .filter(|o| !o.retention.is_evictable())
            .fold(0u64, |acc, o| acc.saturating_add(o.entry.size_bytes));
        (evicted, retained_bytes, protected_t0_bytes)
    } else {
        let report = disk.store_mut().evict_to_budget(budget_bytes);
        (
            report.evicted,
            report.retained_bytes,
            report.protected_t0_bytes,
        )
    };
    let reclaimed = match disk.flush_manifest_and_reclaim() {
        Ok(r) => r,
        Err(e) => return ledger_err_to_output("clear", e, json),
    };
    if json {
        let out = format!(
            "{{\"schema\":{},\"action\":\"clear\",\"outcome\":\"ok\",\"dir\":{},\"evictedEntries\":{},\"retainedEntries\":{},\"retainedBytes\":{},\"protectedT0Bytes\":{},\"reclaimedBlobFiles\":{},\"reclaimedBytes\":{}}}\n",
            json_string(CACHE_SCHEMA),
            json_string(&root.display().to_string()),
            evicted.len(),
            disk.store().len(),
            retained_bytes,
            protected_t0_bytes,
            reclaimed.blob_files,
            reclaimed.bytes,
        );
        MultiplexerOutput::success(out)
    } else {
        MultiplexerOutput::success(format!(
            "fln cache clear ({}): evicted {} entries, retained {} entries ({} bytes, {} T0 protected bytes); deleted {} blob files ({} bytes)\n",
            root.display(),
            evicted.len(),
            disk.store().len(),
            retained_bytes,
            protected_t0_bytes,
            reclaimed.blob_files,
            reclaimed.bytes,
        ))
    }
}

/// Evaluate a FrankenSuite `franken-decision` contract for CLI cache/policy
/// routing using the pinned `franken-decision`, `franken-evidence`, and
/// `franken-kernel` crates (zero forking, bead `U2`).
pub(crate) fn evaluate_cache_policy_decision(
    mode: fln_ledger::decision_contracts::PolicyMode,
    high_contention_prob: f64,
    calibration_score: f64,
) -> Result<
    (
        franken_decision::DecisionOutcome,
        franken_evidence::EvidenceLedger,
    ),
    franken_decision::ValidationError,
> {
    let contract = fln_ledger::decision_contracts::TwoStateLossContract::occ_batching();
    let p_low = (1.0 - high_contention_prob).clamp(0.0, 1.0);
    let posterior = franken_decision::Posterior::new(vec![p_low, 1.0 - p_low])?;
    let ctx = franken_decision::EvalContext {
        calibration_score,
        e_process: 1.0,
        ci_width: 0.1,
        decision_id: franken_kernel::DecisionId::from_raw(1),
        trace_id: franken_kernel::TraceId::from_parts(1_700_000_000_000, 1),
        ts_unix_ms: 1_700_000_000_000,
    };
    fln_ledger::decision_contracts::evaluate_with_evidence(&contract, &posterior, &ctx, mode)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parse_rejects_zero_max_bytes() {
        let err = parse(vec![
            OsString::from("stats"),
            OsString::from("--max-bytes"),
            OsString::from("0"),
        ])
        .expect_err("zero --max-bytes must be refused");
        assert!(err.0.contains("positive"), "{err:?}");
    }

    #[test]
    fn cache_policy_decision_wires_pinned_franken_decision_and_evidence() {
        let (out_adapt, ledger_adapt) = evaluate_cache_policy_decision(
            fln_ledger::decision_contracts::PolicyMode::Adaptive,
            0.1,
            0.95,
        )
        .expect("adaptive evaluation succeeds");
        assert!(!out_adapt.fallback_active);
        assert_eq!(out_adapt.action_name, "speculative_batch");
        assert!(ledger_adapt.is_valid());

        let (out_drift, ledger_drift) = evaluate_cache_policy_decision(
            fln_ledger::decision_contracts::PolicyMode::Adaptive,
            0.1,
            0.60,
        )
        .expect("drifted evaluation succeeds");
        assert!(out_drift.fallback_active);
        assert_eq!(out_drift.action_name, "serialized_conservative");
        assert!(ledger_drift.is_valid());
    }
}
