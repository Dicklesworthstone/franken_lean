//! Automatic flamegraph & folded-stack artifact capture for `fln-bench`
//! (bead `fln-rc1218-bridge-program-gtxv.47`).
//!
//! Guarantees that every ratified `fln-bench` gate bundle carries a verified,
//! non-empty folded-stack file AND standalone SVG flamegraph artifact with explicit
//! profiler provenance (`perf` when host permissions allow on a dedicated post-timing
//! pass so timed trials stay `ProfilerState::Disabled`, or deterministic phase-timer
//! fallback when `perf_event_paranoid` / container sandboxing forbids PMU sampling).

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::fs;
use std::path::Path;
use std::process::{Command, Stdio};

use fln_hash::domain::{Digest, Domain, hash};

use crate::gates::{PerfGateId, ProcessInvocation};

/// Explicit provenance for how the flamegraph artifact was captured.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ProfilerBackend {
    /// Linux `perf record -F 99 -g` + `perf script` on a dedicated non-timed pass.
    LinuxPerf,
    /// Deterministic phase-and-trial wall-clock folded-stack sampler (zero PMU privilege).
    DeterministicPhaseSampler,
}

impl ProfilerBackend {
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::LinuxPerf => "linux-perf",
            Self::DeterministicPhaseSampler => "deterministic-phase-sampler",
        }
    }

    #[must_use]
    pub fn parse(raw: &str) -> Option<Self> {
        match raw {
            "linux-perf" => Some(Self::LinuxPerf),
            "deterministic-phase-sampler" => Some(Self::DeterministicPhaseSampler),
            _ => None,
        }
    }
}

/// One measured trial phase entry used for deterministic folded-stack synthesis.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TrialProfileSample {
    pub role: &'static str,
    pub ordinal: u32,
    pub elapsed_us: u64,
    pub peak_rss_kib: u64,
    pub valid: bool,
}

/// Verified flamegraph artifact emitted alongside every `fln-bench` gate bundle.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FlameArtifact {
    pub backend: ProfilerBackend,
    pub provenance_note: String,
    pub folded_stacks: String,
    pub svg: String,
    pub folded_digest: Digest,
    pub svg_digest: Digest,
    pub svg_bytes: usize,
}

/// Check whether Linux `perf` can run hardware/software sampling cleanly without sudo.
fn try_capture_linux_perf(
    gate: PerfGateId,
    candidate: &ProcessInvocation,
    scratch_dir: &Path,
) -> Result<(String, String), String> {
    let paranoid = fs::read_to_string("/proc/sys/kernel/perf_event_paranoid")
        .ok()
        .and_then(|s| s.trim().parse::<i32>().ok());
    if let Some(level) = paranoid
        && level > 1
    {
        return Err(format!(
            "kernel.perf_event_paranoid={level} (> 1); using deterministic phase sampler"
        ));
    }

    let perf_probe = Command::new("perf")
        .arg("--version")
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .status();
    match perf_probe {
        Ok(s) if s.success() => {}
        _ => return Err("`perf` binary unavailable; using deterministic phase sampler".to_owned()),
    }

    let perf_data = scratch_dir.join("fln_bench_profile.perf.data");
    let mut cmd = Command::new("perf");
    cmd.args(["record", "-F", "99", "-g", "-o"])
        .arg(&perf_data)
        .arg("--")
        .arg(&candidate.binary)
        .args(&candidate.args)
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::null());
    for (k, v) in &candidate.env {
        cmd.env(k, v);
    }
    if let Some(cwd) = &candidate.cwd {
        cmd.current_dir(cwd);
    }
    let status = cmd
        .status()
        .map_err(|e| format!("perf record spawn failed: {e}"))?;
    if !status.success() {
        return Err(format!(
            "perf record exited with {status}; using deterministic phase sampler"
        ));
    }

    let script_out = Command::new("perf")
        .args(["script", "-i"])
        .arg(&perf_data)
        .stdin(Stdio::null())
        .stderr(Stdio::null())
        .output()
        .map_err(|e| format!("perf script failed: {e}"))?;
    if !script_out.status.success() {
        return Err("perf script exited non-zero; using deterministic phase sampler".to_owned());
    }

    let folded = collapse_perf_script(&String::from_utf8_lossy(&script_out.stdout), gate);
    if folded.trim().is_empty() {
        return Err("perf script produced 0 samples; using deterministic phase sampler".to_owned());
    }
    Ok((
        folded,
        "captured via dedicated post-timing `perf record -F 99 -g` pass (zero timed-trial contamination)"
            .to_owned(),
    ))
}

fn collapse_perf_script(script: &str, gate: PerfGateId) -> String {
    let mut counts: BTreeMap<String, u64> = BTreeMap::new();
    let mut current_stack: Vec<String> = Vec::new();
    for line in script.lines() {
        if line.trim().is_empty() {
            if !current_stack.is_empty() {
                current_stack.reverse();
                let key = format!("{};{}", gate.as_str(), current_stack.join(";"));
                *counts.entry(key).or_insert(0) += 1;
                current_stack.clear();
            }
            continue;
        }
        if line.starts_with('\t') || line.starts_with("    ") {
            let parts: Vec<&str> = line.split_whitespace().collect();
            if parts.len() >= 2 {
                let sym = parts[1]
                    .split('+')
                    .next()
                    .unwrap_or(parts[1])
                    .replace(';', "_");
                if !sym.is_empty() {
                    current_stack.push(sym);
                }
            }
        }
    }
    if !current_stack.is_empty() {
        current_stack.reverse();
        let key = format!("{};{}", gate.as_str(), current_stack.join(";"));
        *counts.entry(key).or_insert(0) += 1;
    }
    let mut out = String::new();
    for (stack, weight) in counts {
        let _ = writeln!(out, "{stack} {weight}");
    }
    out
}

/// Capture (or deterministically synthesize) a verified [`FlameArtifact`].
///
/// Always executes profiling strictly outside timed attempts so `ProfilerState::Disabled`
/// holds for all benchmark measurements.
pub fn capture_flame_artifact(
    gate: PerfGateId,
    run_id: &str,
    candidate: Option<&ProcessInvocation>,
    samples: &[TrialProfileSample],
    scratch_dir: Option<&Path>,
    try_linux_perf: bool,
) -> FlameArtifact {
    let (backend, provenance_note, folded_stacks) = match (try_linux_perf, candidate, scratch_dir) {
        (true, Some(inv), Some(dir)) => match try_capture_linux_perf(gate, inv, dir) {
            Ok((folded, note)) => (ProfilerBackend::LinuxPerf, note, folded),
            Err(reason) => (
                ProfilerBackend::DeterministicPhaseSampler,
                reason,
                synthesize_phase_folded_stacks(gate, samples),
            ),
        },
        _ => (
            ProfilerBackend::DeterministicPhaseSampler,
            "deterministic trial/phase wall-clock sampler (zero timed-trial profiler overhead)"
                .to_owned(),
            synthesize_phase_folded_stacks(gate, samples),
        ),
    };

    let svg = render_flamegraph_svg(gate, run_id, backend, &provenance_note, &folded_stacks);
    let folded_digest = hash(Domain::OperationalMeta, folded_stacks.as_bytes());
    let svg_digest = hash(Domain::OperationalMeta, svg.as_bytes());
    let svg_bytes = svg.len();

    FlameArtifact {
        backend,
        provenance_note,
        folded_stacks,
        svg,
        folded_digest,
        svg_digest,
        svg_bytes,
    }
}

/// Synthesize canonical Brendan-Gregg folded stacks from measured trial phases.
#[must_use]
pub fn synthesize_phase_folded_stacks(gate: PerfGateId, samples: &[TrialProfileSample]) -> String {
    let mut buckets: BTreeMap<String, u64> = BTreeMap::new();
    for sample in samples {
        let status_tag = if sample.valid { "valid" } else { "invalid" };
        let stack = format!(
            "fln_bench;{};{};{};trial_{:03}",
            gate.as_str(),
            sample.role,
            status_tag,
            sample.ordinal
        );
        *buckets.entry(stack).or_insert(0) += sample.elapsed_us.max(1);
    }
    if buckets.is_empty() {
        buckets.insert(format!("fln_bench;{};dry_run", gate.as_str()), 1);
    }
    let mut out = String::new();
    for (stack, weight) in buckets {
        let _ = writeln!(out, "{stack} {weight}");
    }
    out
}

/// Render a valid, self-contained, deterministic SVG flamegraph from folded stacks.
#[must_use]
pub fn render_flamegraph_svg(
    gate: PerfGateId,
    run_id: &str,
    backend: ProfilerBackend,
    note: &str,
    folded_stacks: &str,
) -> String {
    let mut rows: Vec<(Vec<&str>, u64)> = Vec::new();
    let mut total_weight: u64 = 0;
    let mut max_depth: usize = 1;

    for line in folded_stacks.lines() {
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        if let Some((stack, weight_str)) = trimmed.rsplit_once(' ')
            && let Ok(weight) = weight_str.parse::<u64>()
            && weight > 0
        {
            let frames: Vec<&str> = stack.split(';').collect();
            max_depth = max_depth.max(frames.len());
            total_weight = total_weight.saturating_add(weight);
            rows.push((frames, weight));
        }
    }
    if total_weight == 0 {
        total_weight = 1;
    }

    let width = 1200_usize;
    let frame_h = 22_usize;
    let header_h = 56_usize;
    let footer_h = 28_usize;
    let height = header_h + (max_depth + 1) * frame_h + footer_h;

    let mut svg = String::with_capacity(4096);
    let _ = writeln!(
        svg,
        "<svg xmlns=\"http://www.w3.org/2000/svg\" width=\"{width}\" height=\"{height}\" viewBox=\"0 0 {width} {height}\">"
    );
    let _ = writeln!(
        svg,
        "  <rect x=\"0\" y=\"0\" width=\"{width}\" height=\"{height}\" fill=\"#12151c\"/>"
    );
    let _ = writeln!(
        svg,
        "  <text x=\"16\" y=\"26\" fill=\"#e8edf7\" font-family=\"monospace\" font-size=\"15\" font-weight=\"bold\">FrankenLean fln-bench Flamegraph — {} ({})</text>",
        xml_escape(gate.as_str()),
        xml_escape(run_id)
    );
    let _ = writeln!(
        svg,
        "  <text x=\"16\" y=\"44\" fill=\"#9aa6bf\" font-family=\"monospace\" font-size=\"11\">backend={} | total_weight={} | {}</text>",
        xml_escape(backend.as_str()),
        total_weight,
        xml_escape(note)
    );

    // Aggregate spans at each depth level in deterministic order.
    let usable_w = (width - 32) as f64;
    let base_y = (height - footer_h - frame_h) as f64;
    // Root bar (`all`)
    let _ = writeln!(
        svg,
        "  <g><title>all ({total_weight}, 100.00%)</title><rect x=\"16\" y=\"{base_y:.1}\" width=\"{usable_w:.1}\" height=\"{}\" fill=\"#d97706\" stroke=\"#12151c\" stroke-width=\"1\"/><text x=\"20\" y=\"{:.1}\" fill=\"#0b0e14\" font-family=\"monospace\" font-size=\"11\">all ({total_weight})</text></g>",
        frame_h - 2,
        base_y + 14.0
    );

    let mut cursor_x = 16.0_f64;
    for (idx, (frames, weight)) in rows.iter().enumerate() {
        let span_w = (usable_w * (*weight as f64) / (total_weight as f64)).max(1.0);
        let pct = 100.0 * (*weight as f64) / (total_weight as f64);
        for (depth, frame) in frames.iter().enumerate() {
            let y = base_y - ((depth + 1) * frame_h) as f64;
            let color = palette_color(idx + depth);
            let label = if span_w >= 48.0 {
                truncate_label(frame, ((span_w - 8.0) / 6.8) as usize)
            } else {
                String::new()
            };
            let _ = writeln!(
                svg,
                "  <g><title>{} ({weight}, {pct:.2}%)</title><rect x=\"{cursor_x:.2}\" y=\"{y:.1}\" width=\"{span_w:.2}\" height=\"{}\" fill=\"{color}\" stroke=\"#12151c\" stroke-width=\"0.6\"/>{}</g>",
                xml_escape(frame),
                frame_h - 2,
                if label.is_empty() {
                    String::new()
                } else {
                    format!(
                        "<text x=\"{:.2}\" y=\"{:.1}\" fill=\"#0b0e14\" font-family=\"monospace\" font-size=\"11\">{}</text>",
                        cursor_x + 3.0,
                        y + 14.0,
                        xml_escape(&label)
                    )
                }
            );
        }
        cursor_x += span_w;
    }

    let _ = writeln!(
        svg,
        "  <text x=\"16\" y=\"{}\" fill=\"#7d8aa6\" font-family=\"monospace\" font-size=\"10\">fln-bench flame artifact (FL-INV-01 deterministic SVG)</text>",
        height - 8
    );
    svg.push_str("</svg>\n");
    svg
}

fn palette_color(seed: usize) -> &'static str {
    const PALETTE: [&str; 8] = [
        "#f59e0b", "#fb923c", "#f97316", "#ef4444", "#fbbf24", "#eab308", "#fdba74", "#f87171",
    ];
    PALETTE[seed % PALETTE.len()]
}

fn truncate_label(s: &str, max_chars: usize) -> String {
    if max_chars < 2 {
        return String::new();
    }
    let count = s.chars().count();
    if count <= max_chars {
        s.to_owned()
    } else {
        let mut out: String = s.chars().take(max_chars - 1).collect();
        out.push('~');
        out
    }
}

fn xml_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '&' => out.push_str("&amp;"),
            '<' => out.push_str("&lt;"),
            '>' => out.push_str("&gt;"),
            '"' => out.push_str("&quot;"),
            '\'' => out.push_str("&apos;"),
            c => out.push(c),
        }
    }
    out
}

/// Validate that a flamegraph SVG file on disk exists, is non-empty, contains valid
/// SVG framing, and matches its recorded canonical digest.
pub fn verify_flame_artifact_file(
    svg_path: &Path,
    expected_bytes: usize,
    expected_digest_hex: &str,
) -> Result<usize, String> {
    if expected_bytes == 0 {
        return Err("flame artifact declares 0 bytes (empty flame artifact refused)".to_owned());
    }
    let raw = fs::read(svg_path).map_err(|e| {
        format!(
            "missing or unreadable flame artifact `{}`: {e}",
            svg_path.display()
        )
    })?;
    if raw.is_empty() {
        return Err(format!(
            "flame artifact `{}` is 0 bytes",
            svg_path.display()
        ));
    }
    if raw.len() != expected_bytes {
        return Err(format!(
            "flame artifact byte-length mismatch: on-disk {} != declared {expected_bytes}",
            raw.len()
        ));
    }
    let text = std::str::from_utf8(&raw)
        .map_err(|_| "flame artifact is not valid UTF-8 SVG".to_owned())?;
    if !text.contains("<svg") || !text.contains("</svg>") {
        return Err("flame artifact does not contain valid <svg>...</svg> markup".to_owned());
    }
    let actual_digest = hash(Domain::OperationalMeta, &raw).to_string();
    if actual_digest != expected_digest_hex {
        return Err(format!(
            "flame artifact digest mismatch: on-disk {actual_digest} != declared {expected_digest_hex}"
        ));
    }
    Ok(raw.len())
}
