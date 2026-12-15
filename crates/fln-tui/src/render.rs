//! §16.4 — Bounded deterministic terminal rendering for `fln goals`, build
//! progress, and Tribunal dashboards across ANSI, No-Color, and Assistive
//! plain-text modes, flicker-free diff-based redraw, Unicode width clipping,
//! terminal-escape sanitization, and ANSI-free `fln.goals.tui/1` robot NDJSON.

use std::fmt::Write as _;

use crate::session::{
    DisplayGrade, SnapshotBinding, TuiDiagnostic, TuiLimits, WidgetGrade, WidgetProjection,
};
use crate::{BuildProgressPanel, GoalsPanel, PanelBudget, TerminalSize, TribunalPanel};

/// Human terminal rendering mode (§16.4).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum RenderMode {
    /// 16-color / ANSI SGR styling for interactive SSH/tmux terminals.
    AnsiColor,
    /// Zero ANSI escape codes (`NO_COLOR=1` compliant) with ASCII/Unicode box layout.
    NoColor,
    /// Decoration-free plain-text projection optimized for screen readers / assistive tech.
    AssistivePlainText,
}

/// A single bounded, deterministic rendered terminal frame.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RenderedFrame {
    pub width: u16,
    pub height: u16,
    pub lines: Vec<String>,
    /// `true` iff any content was clipped due to `PanelBudget`, `TerminalSize`, or `TuiLimits`.
    pub truncated: bool,
}

/// One changed row emitted by [`FrameDiffer`] for flicker-free redraw.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FramePatch {
    pub row: u16,
    pub line: String,
}

/// Minimal diff between consecutive [`RenderedFrame`]s.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FrameDiff {
    pub patches: Vec<FramePatch>,
    pub cleared_rows: Vec<u16>,
    pub is_noop: bool,
}

/// Flicker-free diff-based redraw engine (§16.4): computes exact changed rows
/// and reports `is_noop == true` with zero patches on identical consecutive frames.
#[derive(Debug, Clone, Default)]
pub struct FrameDiffer {
    previous: Option<RenderedFrame>,
}

impl FrameDiffer {
    pub fn new() -> Self {
        Self { previous: None }
    }

    pub fn reset(&mut self) {
        self.previous = None;
    }

    pub fn diff_and_commit(&mut self, next: &RenderedFrame) -> FrameDiff {
        let mut patches = Vec::new();
        let mut cleared_rows = Vec::new();

        match &self.previous {
            None => {
                for (i, line) in next.lines.iter().enumerate() {
                    patches.push(FramePatch {
                        row: i as u16,
                        line: line.clone(),
                    });
                }
            }
            Some(prev) => {
                let max_rows = prev.lines.len().max(next.lines.len());
                for row in 0..max_rows {
                    match (prev.lines.get(row), next.lines.get(row)) {
                        (Some(old_l), Some(new_l)) if old_l == new_l => {}
                        (_, Some(new_l)) => {
                            patches.push(FramePatch {
                                row: row as u16,
                                line: new_l.clone(),
                            });
                        }
                        (Some(_), None) => {
                            cleared_rows.push(row as u16);
                        }
                        (None, None) => {}
                    }
                }
            }
        }

        let is_noop = patches.is_empty() && cleared_rows.is_empty();
        self.previous = Some(next.clone());
        FrameDiff {
            patches,
            cleared_rows,
            is_noop,
        }
    }
}

/// Returns `true` iff `s` contains any ASCII ESC (`0x1b`) byte.
pub fn contains_ansi_escape(s: &str) -> bool {
    s.as_bytes().contains(&0x1b)
}

fn skip_control_string(chars: &mut std::iter::Peekable<std::str::Chars<'_>>, allow_bel: bool) {
    while let Some(c) = chars.next() {
        if (allow_bel && c == '\x07') || c == '\u{009C}' {
            break;
        }
        if c == '\x1b' && chars.peek() == Some(&'\\') {
            chars.next();
            break;
        }
    }
}

/// Strip ALL ECMA-48 / ANSI escape sequences (CSI, OSC, DCS, SOS, PM, APC,
/// 2-byte/intermediate ESC sequences, and 8-bit C1 equivalents) plus C0/C1
/// control characters from untrusted Lean identifiers, goal text, diagnostics,
/// or widget payloads so hostile text can NEVER inject terminal escapes or
/// contaminate robot output!
pub fn sanitize_terminal_text(input: &str) -> String {
    let mut out = String::with_capacity(input.len());
    let mut chars = input.chars().peekable();
    while let Some(ch) = chars.next() {
        if ch == '\x1b' {
            match chars.peek().copied() {
                Some('[') => {
                    // Skip CSI sequence until final byte 0x40..=0x7E.
                    chars.next();
                    for c in chars.by_ref() {
                        if ('@'..='~').contains(&c) {
                            break;
                        }
                    }
                }
                Some(']') => {
                    // Skip OSC sequence until BEL (`\x07`), 7-bit ST (`\x1b\\`), or 8-bit ST.
                    chars.next();
                    skip_control_string(&mut chars, true);
                }
                Some('P' | 'X' | '^' | '_') => {
                    // Skip DCS / SOS / PM / APC control string until 7-bit or 8-bit ST.
                    chars.next();
                    skip_control_string(&mut chars, false);
                }
                Some(c) if (' '..='/').contains(&c) => {
                    // Skip nF intermediate bytes (0x20..=0x2F) followed by one final byte (0x30..=0x7E).
                    while let Some(&ic) = chars.peek() {
                        if (' '..='/').contains(&ic) {
                            chars.next();
                        } else {
                            break;
                        }
                    }
                    if let Some(&fc) = chars.peek()
                        && ('0'..='~').contains(&fc)
                    {
                        chars.next();
                    }
                }
                Some(c) if ('0'..='~').contains(&c) => {
                    // Skip 2-byte ESC sequence (e.g. `ESC c` RIS reset, `ESC 7`/`ESC 8`).
                    chars.next();
                }
                _ => {}
            }
            continue;
        }
        if ch == '\u{009B}' {
            // Strip 8-bit C1 CSI sequence until final byte 0x40..=0x7E.
            for c in chars.by_ref() {
                if ('@'..='~').contains(&c) {
                    break;
                }
            }
            continue;
        }
        if ch == '\u{009D}' {
            // Strip 8-bit C1 OSC sequence.
            skip_control_string(&mut chars, true);
            continue;
        }
        if matches!(ch, '\u{0090}' | '\u{0098}' | '\u{009E}' | '\u{009F}') {
            // Strip 8-bit C1 DCS / SOS / PM / APC control string.
            skip_control_string(&mut chars, false);
            continue;
        }
        if ch == '\t' {
            out.push(' ');
        } else if ch.is_control() {
            // Strip CR/LF/NUL/BEL/C1 controls for single-line cell safety.
            continue;
        } else {
            out.push(ch);
        }
    }
    out
}

/// Approximate East-Asian / Unicode terminal cell display width for a single
/// scalar value (combining marks = 0, CJK/wide/emoji = 2, ordinary = 1).
pub fn char_display_width(ch: char) -> usize {
    let cp = ch as u32;
    if ch.is_control() {
        return 0;
    }
    // Combining diacritical marks and zero-width formatters.
    if (0x0300..=0x036F).contains(&cp)
        || (0x1AB0..=0x1AFF).contains(&cp)
        || (0x1DC0..=0x1DFF).contains(&cp)
        || (0x200B..=0x200F).contains(&cp)
        || (0x20D0..=0x20FF).contains(&cp)
        || (0xFE00..=0xFE0F).contains(&cp)
        || (0xFE20..=0xFE2F).contains(&cp)
    {
        return 0;
    }
    // East Asian Wide / Fullwidth + common emoji blocks.
    if (0x1100..=0x115F).contains(&cp)
        || (0x2E80..=0xA4CF).contains(&cp)
        || (0xAC00..=0xD7A3).contains(&cp)
        || (0xF900..=0xFAFF).contains(&cp)
        || (0xFE10..=0xFE19).contains(&cp)
        || (0xFE30..=0xFE6F).contains(&cp)
        || (0xFF00..=0xFF60).contains(&cp)
        || (0xFFE0..=0xFFE6).contains(&cp)
        || (0x1F300..=0x1FAFF).contains(&cp)
        || (0x20000..=0x3FFFD).contains(&cp)
    {
        return 2;
    }
    1
}

/// Compute total terminal cell display width of a sanitized string.
pub fn str_display_width(s: &str) -> usize {
    s.chars().map(char_display_width).sum()
}

/// Truncate a string to fit within `max_cols` terminal cells cleanly on
/// character boundaries, appending `...` (or `~` on ultra-narrow widths) when clipped.
pub fn truncate_display_width(input: &str, max_cols: usize) -> (String, bool) {
    truncate_line(input, max_cols, usize::MAX)
}

fn truncate_line(input: &str, max_cols: usize, max_chars: usize) -> (String, bool) {
    let clean = sanitize_terminal_text(input);
    if max_cols == 0 || max_chars == 0 {
        return (String::new(), !clean.is_empty());
    }
    if str_display_width(&clean) <= max_cols && clean.chars().count() <= max_chars {
        return (clean, false);
    }
    let ellipsis = if max_cols.min(max_chars) >= 4 {
        "..."
    } else {
        "~"
    };
    let ellipsis_w = ellipsis.len();
    let target_w = max_cols.saturating_sub(ellipsis_w);
    let mut out = String::new();
    let mut used = 0usize;
    for ch in clean.chars().take(max_chars - ellipsis_w) {
        let w = char_display_width(ch);
        if used + w > target_w {
            break;
        }
        out.push(ch);
        used += w;
    }
    out.push_str(ellipsis);
    (out, true)
}

// Include obligations omitted upstream as well as goals hidden by this view.
fn goal_counts(panel: &GoalsPanel, limits: TuiLimits) -> (usize, usize) {
    let shown = panel.goals.len().min(limits.max_goals);
    let hidden = (panel.goals.len() - shown).saturating_add(panel.remaining as usize);
    (shown, hidden)
}

/// Render the live `fln goals` InfoView panel within exact `(TerminalSize, PanelBudget, TuiLimits)`.
///
/// Guarantees:
/// - Line count NEVER exceeds `min(size.rows, budget.goals_lines)`;
/// - Hypotheses stay in exact declaration order (marking inaccessible ones with `✝`);
/// - Provisional/unreceipted goals ALWAYS display `[PROVISIONAL]` (never `[VERIFIED]`);
/// - Unsupported OQ-7 widgets ALWAYS emit a bounded explicit fallback summary;
/// - `NoColor` and `AssistivePlainText` emit ZERO ANSI escape bytes!
#[allow(clippy::too_many_arguments)]
pub fn render_goals_panel(
    panel: &GoalsPanel,
    binding: &SnapshotBinding,
    diagnostics: &[TuiDiagnostic],
    widgets: &[WidgetProjection],
    size: TerminalSize,
    budget: PanelBudget,
    limits: TuiLimits,
    mode: RenderMode,
) -> RenderedFrame {
    let max_rows = usize::from(size.rows.min(budget.goals_lines));
    let max_cols = usize::from(size.cols).min(limits.max_line_chars);

    // Anti-promotion law: re-verify grade right at render time!
    let grade = DisplayGrade::for_panel(panel, binding);
    let (shown_goals, hidden_goals) = goal_counts(panel, limits);
    let mut omitted = hidden_goals > 0;

    let mut raw_lines: Vec<(Option<&'static str>, String)> = Vec::new();
    let cursor = panel
        .cursor_name
        .as_ref()
        .map(|n| sanitize_terminal_text(&n.to_display_string()))
        .unwrap_or_else(|| "<top>".to_owned());

    let grade_tag = match grade {
        DisplayGrade::Verified => "[VERIFIED]",
        DisplayGrade::Provisional => "[PROVISIONAL]",
    };
    let grade_ansi = match grade {
        DisplayGrade::Verified => Some("\x1b[32m"),
        DisplayGrade::Provisional => Some("\x1b[33m"),
    };
    raw_lines.push((
        grade_ansi,
        format!(
            "fln goals {grade_tag} {cursor} (gen={}, snap={}, v{})",
            binding.publication_generation, binding.snapshot_id, binding.document_version
        ),
    ));

    if panel.goals.is_empty() && hidden_goals == 0 {
        let message = match grade {
            DisplayGrade::Verified => "No goals (proof complete at cursor)",
            DisplayGrade::Provisional => "No goals at cursor (provisional)",
        };
        raw_lines.push((grade_ansi, message.to_owned()));
    } else {
        for goal in &panel.goals[..shown_goals] {
            let tag_str = goal
                .tag
                .as_deref()
                .map(|t| format!(" case {}", sanitize_terminal_text(t)))
                .unwrap_or_default();
            raw_lines.push((
                Some("\x1b[1m"),
                format!("Goal #{}{tag_str}", goal.index.saturating_add(1)),
            ));

            // Preserve EXACT hypothesis declaration order!
            let shown_hyps = goal.hypotheses.len().min(limits.max_hypotheses_per_goal);
            for hyp in &goal.hypotheses[..shown_hyps] {
                let mut hname = sanitize_terminal_text(&hyp.name.to_display_string());
                if hyp.inaccessible {
                    hname.push('✝');
                }
                let ty = sanitize_terminal_text(&hyp.ty_text);
                let line = match &hyp.value_text {
                    Some(val) => format!("  {hname} : {ty} := {}", sanitize_terminal_text(val)),
                    None => format!("  {hname} : {ty}"),
                };
                raw_lines.push((None, line));
            }
            if goal.hypotheses.len() > shown_hyps {
                omitted = true;
                raw_lines.push((
                    Some("\x1b[2m"),
                    format!(
                        "  ... +{} more hypothesis(es)",
                        goal.hypotheses.len() - shown_hyps
                    ),
                ));
            }

            let turnstile = if mode == RenderMode::AssistivePlainText {
                "|-"
            } else {
                "⊢"
            };
            raw_lines.push((
                Some("\x1b[36m"),
                format!(
                    "  {turnstile} {}",
                    sanitize_terminal_text(&goal.target_text)
                ),
            ));
        }
        if hidden_goals > 0 {
            raw_lines.push((Some("\x1b[2m"), format!("... +{hidden_goals} more goal(s)")));
        }
    }

    // Diagnostics section (never silently dropped!).
    if !diagnostics.is_empty() {
        let shown_diags = diagnostics.len().min(limits.max_diagnostics);
        raw_lines.push((
            Some("\x1b[1m"),
            format!("Diagnostics ({}):", diagnostics.len()),
        ));
        for diag in &diagnostics[..shown_diags] {
            let color = match diag.severity {
                crate::session::DiagnosticSeverity::Error => Some("\x1b[31m"),
                crate::session::DiagnosticSeverity::Warning => Some("\x1b[33m"),
                _ => None,
            };
            raw_lines.push((
                color,
                format!(
                    "  [{}] {}:{}: {}",
                    diag.severity,
                    diag.line,
                    diag.column,
                    sanitize_terminal_text(&diag.message)
                ),
            ));
        }
        if diagnostics.len() > shown_diags {
            omitted = true;
            raw_lines.push((
                Some("\x1b[2m"),
                format!(
                    "  ... +{} more diagnostic(s)",
                    diagnostics.len() - shown_diags
                ),
            ));
        }
    }

    // OQ-7 bounded widget projections (unsupported widgets render explicit fallback!).
    if !widgets.is_empty() {
        let shown_widgets = widgets.len().min(limits.max_widgets);
        for w in &widgets[..shown_widgets] {
            let w_kind = sanitize_terminal_text(&w.widget_kind);
            let w_id = sanitize_terminal_text(&w.widget_id);
            let reason_suffix = match &w.grade {
                WidgetGrade::NativeText => String::new(),
                WidgetGrade::GradedFallback { reason } | WidgetGrade::Unsupported { reason } => {
                    format!(" ({})", sanitize_terminal_text(reason))
                }
            };
            raw_lines.push((
                Some("\x1b[35m"),
                format!(
                    "Widget [{}] {w_kind}#{w_id}{reason_suffix}",
                    w.grade.label()
                ),
            ));
            let shown_wlines = w.lines.len().min(limits.max_widget_lines);
            for wl in &w.lines[..shown_wlines] {
                raw_lines.push((None, format!("  {}", sanitize_terminal_text(wl))));
            }
            if w.lines.len() > shown_wlines {
                omitted = true;
                raw_lines.push((
                    Some("\x1b[2m"),
                    format!(
                        "  ... +{} widget line(s) clipped",
                        w.lines.len() - shown_wlines
                    ),
                ));
            }
        }
        if widgets.len() > shown_widgets {
            omitted = true;
            raw_lines.push((
                Some("\x1b[2m"),
                format!("... +{} more widget(s)", widgets.len() - shown_widgets),
            ));
        }
    }

    let mut frame =
        finalize_bounded_frame(raw_lines, max_cols, max_rows, limits.max_line_chars, mode);
    frame.truncated |= omitted;
    frame
}

/// Render the incremental build progress panel within exact bounds.
pub fn render_build_progress(
    panel: &BuildProgressPanel,
    size: TerminalSize,
    budget: PanelBudget,
    mode: RenderMode,
) -> RenderedFrame {
    let max_rows = usize::from(size.rows.min(budget.progress_lines));
    let max_cols = usize::from(size.cols);

    let mut raw_lines: Vec<(Option<&'static str>, String)> = Vec::new();
    let status = if panel.in_progress { "running" } else { "done" };
    raw_lines.push((
        Some("\x1b[1m"),
        format!(
            "Build progress [{status}] elapsed={}ms modules={}",
            panel.elapsed_ms,
            panel.modules.len()
        ),
    ));

    for m in &panel.modules {
        let frac = if m.fraction.is_finite() {
            m.fraction.clamp(0.0, 1.0)
        } else {
            0.0
        };
        let filled = ((frac * 10.0).round() as usize).min(10);
        let bar = format!("[{}{}]", "#".repeat(filled), "-".repeat(10 - filled));
        let counts = match m.declarations_total {
            Some(tot) => format!("{}/{tot}", m.declarations_done),
            None => format!("{}", m.declarations_done),
        };
        raw_lines.push((
            None,
            format!(
                "  {} {:<9} {bar} {:>3}% ({counts})",
                sanitize_terminal_text(&m.name.to_display_string()),
                m.phase.to_string(),
                (frac * 100.0).round() as u32
            ),
        ));
    }

    finalize_bounded_frame(raw_lines, max_cols, max_rows, usize::MAX, mode)
}

/// Render the Tribunal conformance dashboard within exact bounds.
pub fn render_tribunal_panel(
    panel: &TribunalPanel,
    size: TerminalSize,
    budget: PanelBudget,
    mode: RenderMode,
) -> RenderedFrame {
    let max_rows = usize::from(size.rows.min(budget.tribunal_lines));
    let max_cols = usize::from(size.cols);

    let mut raw_lines: Vec<(Option<&'static str>, String)> = Vec::new();
    let drift_badge = if panel.has_drift {
        "DRIFT ALERT"
    } else {
        "in-sync"
    };
    let hdr_color = if panel.has_drift {
        Some("\x1b[31m")
    } else {
        Some("\x1b[32m")
    };
    raw_lines.push((
        hdr_color,
        format!(
            "Tribunal Dashboard [{drift_badge}] census_ts={} surfaces={}",
            panel.census_timestamp,
            panel.rows.len()
        ),
    ));
    raw_lines.push((
        Some("\x1b[1m"),
        "Surface              | Ev | Rel | Pass | Fail | Pend".to_owned(),
    ));
    let mut omitted = false;
    for row in &panel.rows {
        let color = if row.failing > 0 {
            Some("\x1b[31m")
        } else {
            None
        };
        let (surf, clipped) = truncate_display_width(&row.surface, 20);
        omitted |= clipped;
        let pad = 20usize.saturating_sub(str_display_width(&surf));
        raw_lines.push((
            color,
            format!(
                "{surf}{} | L{} | R{}  | {:>4} | {:>4} | {:>4}",
                " ".repeat(pad),
                row.evidence_level,
                row.release_level,
                row.passing,
                row.failing,
                row.pending
            ),
        ));
    }

    let mut frame = finalize_bounded_frame(raw_lines, max_cols, max_rows, usize::MAX, mode);
    frame.truncated |= omitted;
    frame
}

fn finalize_bounded_frame(
    raw_lines: Vec<(Option<&'static str>, String)>,
    max_cols: usize,
    max_rows: usize,
    max_chars: usize,
    mode: RenderMode,
) -> RenderedFrame {
    if max_rows == 0 || max_cols == 0 {
        return RenderedFrame {
            width: max_cols as u16,
            height: 0,
            lines: Vec::new(),
            truncated: !raw_lines.is_empty(),
        };
    }

    let mut truncated = false;
    let over_rows = raw_lines.len() > max_rows;
    let take_count = if over_rows {
        truncated = true;
        max_rows.saturating_sub(1)
    } else {
        raw_lines.len()
    };

    let mut lines = Vec::with_capacity(max_rows.min(raw_lines.len()));
    for (ansi, text) in raw_lines.iter().take(take_count) {
        let (clipped, was_clipped) = truncate_line(text, max_cols, max_chars);
        if was_clipped {
            truncated = true;
        }
        let styled = match (mode, ansi) {
            (RenderMode::AnsiColor, Some(code)) => format!("{code}{clipped}\x1b[0m"),
            _ => clipped,
        };
        lines.push(styled);
    }

    if over_rows && max_rows >= 1 {
        let hidden = raw_lines.len() - take_count;
        let (footer, _) =
            truncate_display_width(&format!("... (+{hidden} line(s) truncated)"), max_cols);
        lines.push(footer);
    }

    RenderedFrame {
        width: max_cols as u16,
        height: lines.len() as u16,
        lines,
        truncated,
    }
}

/// Emit a single-line, decoration-free, guaranteed ANSI-free canonical
/// `fln.goals.tui/1` NDJSON record for machine/agent consumers (§16.4).
pub fn render_goals_robot_ndjson(
    panel: &GoalsPanel,
    binding: &SnapshotBinding,
    diagnostics: &[TuiDiagnostic],
    widgets: &[WidgetProjection],
    limits: TuiLimits,
) -> String {
    let grade = DisplayGrade::for_panel(panel, binding);

    let mut out = String::with_capacity(512);
    out.push('{');
    out.push_str("\"schema\":\"fln.goals.tui/1\",");
    let _ = write!(
        out,
        "\"session_id\":\"{}\",",
        json_clean(&binding.session_id)
    );
    let _ = write!(
        out,
        "\"document_uri\":\"{}\",",
        json_clean(&binding.document_uri)
    );
    let _ = write!(out, "\"document_version\":{},", binding.document_version);
    let _ = write!(
        out,
        "\"publication_generation\":{},",
        binding.publication_generation
    );
    let _ = write!(out, "\"request_id\":{},", binding.request_id);
    let _ = write!(out, "\"snapshot_id\":{},", binding.snapshot_id);
    let _ = write!(out, "\"epoch\":{},", binding.epoch);
    let _ = write!(
        out,
        "\"logical_root\":\"{}\",",
        hex_32(&binding.logical_root)
    );
    match binding.receipt_digest {
        Some(rd) => {
            let _ = write!(out, "\"receipt_digest\":\"{}\",", hex_32(&rd));
        }
        None => out.push_str("\"receipt_digest\":null,"),
    }
    let _ = write!(out, "\"grade\":\"{grade}\",");
    match &panel.cursor_name {
        Some(c) => {
            let _ = write!(
                out,
                "\"cursor\":\"{}\",",
                json_clean(&c.to_display_string())
            );
        }
        None => out.push_str("\"cursor\":null,"),
    }
    let (shown_goals, hidden_goals) = goal_counts(panel, limits);
    let _ = write!(out, "\"remaining_goals\":{hidden_goals},");

    // Goals array (exact order).
    out.push_str("\"goals\":[");
    let mut clipped_goals = hidden_goals > 0;
    for (gi, g) in panel.goals[..shown_goals].iter().enumerate() {
        if gi > 0 {
            out.push(',');
        }
        let _ = write!(out, "{{\"index\":{},", g.index);
        match &g.tag {
            Some(t) => {
                let _ = write!(out, "\"tag\":\"{}\",", json_clean(t));
            }
            None => out.push_str("\"tag\":null,"),
        }
        let _ = write!(out, "\"target\":\"{}\",", json_clean(&g.target_text));
        out.push_str("\"hypotheses\":[");
        let shown_hyps = g.hypotheses.len().min(limits.max_hypotheses_per_goal);
        for (hi, h) in g.hypotheses[..shown_hyps].iter().enumerate() {
            if hi > 0 {
                out.push(',');
            }
            let _ = write!(
                out,
                "{{\"name\":\"{}\",\"type\":\"{}\",\"inaccessible\":{}",
                json_clean(&h.name.to_display_string()),
                json_clean(&h.ty_text),
                h.inaccessible
            );
            match &h.value_text {
                Some(v) => {
                    let _ = write!(out, ",\"value\":\"{}\"}}", json_clean(v));
                }
                None => out.push_str(",\"value\":null}"),
            }
        }
        let clipped = g.hypotheses.len() - shown_hyps;
        clipped_goals |= clipped > 0;
        let _ = write!(out, "],\"clipped_hypotheses\":{clipped}}}");
    }
    out.push_str("],");

    // Diagnostics array.
    out.push_str("\"diagnostics\":[");
    let shown_diags = diagnostics.len().min(limits.max_diagnostics);
    for (di, d) in diagnostics[..shown_diags].iter().enumerate() {
        if di > 0 {
            out.push(',');
        }
        let _ = write!(
            out,
            "{{\"severity\":\"{}\",\"line\":{},\"column\":{},\"message\":\"{}\"}}",
            d.severity,
            d.line,
            d.column,
            json_clean(&d.message)
        );
    }
    out.push_str("],");

    // OQ-7 widgets array.
    out.push_str("\"widgets\":[");
    let shown_widgets = widgets.len().min(limits.max_widgets);
    for (wi, w) in widgets[..shown_widgets].iter().enumerate() {
        if wi > 0 {
            out.push(',');
        }
        let reason_json = match &w.grade {
            WidgetGrade::NativeText => "null".to_owned(),
            WidgetGrade::GradedFallback { reason } | WidgetGrade::Unsupported { reason } => {
                format!("\"{}\"", json_clean(reason))
            }
        };
        let _ = write!(
            out,
            "{{\"id\":\"{}\",\"kind\":\"{}\",\"grade\":\"{}\",\"reason\":{},\"lines\":[",
            json_clean(&w.widget_id),
            json_clean(&w.widget_kind),
            w.grade.label(),
            reason_json
        );
        let shown_wlines = w.lines.len().min(limits.max_widget_lines);
        for (li, l) in w.lines[..shown_wlines].iter().enumerate() {
            if li > 0 {
                out.push(',');
            }
            let _ = write!(out, "\"{}\"", json_clean(l));
        }
        let _ = write!(
            out,
            "],\"clipped_lines\":{}}}",
            w.lines.len() - shown_wlines
        );
    }
    let _ = write!(
        out,
        "],\"truncated\":{{\"goals\":{},\"diagnostics\":{},\"widgets\":{}}}}}",
        clipped_goals,
        diagnostics.len() > shown_diags,
        widgets.len() > shown_widgets
    );
    out
}

fn json_clean(input: &str) -> String {
    let clean = sanitize_terminal_text(input);
    let mut out = String::with_capacity(clean.len());
    for ch in clean.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            c if (c as u32) < 0x20 => {
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out
}

fn hex_32(bytes: &[u8; 32]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut s = String::with_capacity(64);
    for &b in bytes {
        s.push(HEX[(b >> 4) as usize] as char);
        s.push(HEX[(b & 0x0f) as usize] as char);
    }
    s
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sanitize_terminal_text_strips_dcs_apc_pm_sos_c1_and_two_byte_escapes() {
        // DCS (tmux passthrough / Sixel), APC (Kitty graphics), PM, SOS:
        assert_eq!(
            sanitize_terminal_text("a\x1bPtmux;\x1b\x1b]52;c;evil\x07\x1b\\b"),
            "ab"
        );
        assert_eq!(sanitize_terminal_text("a\x1b_Ga=T,f=100;AAAA\x1b\\b"), "ab");
        assert_eq!(sanitize_terminal_text("a\x1b^private\u{009C}b"), "ab");
        assert_eq!(sanitize_terminal_text("a\x1bXstart-of-str\x1b\\b"), "ab");
        // 8-bit C1 OSC / DCS / APC with 8-bit ST and BEL:
        assert_eq!(sanitize_terminal_text("a\u{009D}0;evil-title\x07b"), "ab");
        assert_eq!(
            sanitize_terminal_text("a\u{009D}0;evil-title\u{009C}b"),
            "ab"
        );
        assert_eq!(
            sanitize_terminal_text("a\u{0090}dcs-payload\u{009C}b"),
            "ab"
        );
        assert_eq!(sanitize_terminal_text("a\u{009F}apc-payload\x1b\\b"), "ab");
        // 2-byte and intermediate ESC sequences (RIS reset, charset designate):
        assert_eq!(sanitize_terminal_text("a\x1bcb"), "ab");
        assert_eq!(sanitize_terminal_text("a\x1b(Bb"), "ab");
        // Unicode math after lone ESC is preserved:
        assert_eq!(sanitize_terminal_text("∀\x1bα"), "∀α");
    }
}
