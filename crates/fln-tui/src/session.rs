//! §16.4 — Lantern-parity snapshot session guard, generation/epoch monotonicity,
//! provisional-vs-verified anti-promotion law, diagnostics, and OQ-7 graded
//! widget projection models for the terminal InfoView (`fln goals`).

use std::fmt;

use fln_core::name::Name;

use crate::GoalsPanel;

/// Explicit rendering and session bounds for terminal surfaces (FL-INV-07).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TuiLimits {
    pub max_goals: usize,
    pub max_hypotheses_per_goal: usize,
    pub max_diagnostics: usize,
    pub max_widgets: usize,
    pub max_widget_lines: usize,
    pub max_line_chars: usize,
}

impl Default for TuiLimits {
    fn default() -> Self {
        Self {
            max_goals: 128,
            max_hypotheses_per_goal: 512,
            max_diagnostics: 256,
            max_widgets: 32,
            max_widget_lines: 12,
            max_line_chars: 4096,
        }
    }
}

/// Typed non-answer reason for TUI operations (FL-INV-07).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TuiInconclusive {
    Cancelled,
    BudgetExceeded,
}

impl fmt::Display for TuiInconclusive {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Cancelled => write!(f, "cancelled"),
            Self::BudgetExceeded => write!(f, "render budget exceeded"),
        }
    }
}

/// Typed TUI session and rendering errors separating stale-generation /
/// epoch-mismatch / disconnect states from bounded stops.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TuiError {
    StaleGeneration {
        current_generation: u64,
        received_generation: u64,
    },
    StaleDocumentVersion {
        current_version: u64,
        received_version: u64,
    },
    EpochMismatch {
        expected: u64,
        actual: u64,
    },
    SessionMismatch {
        expected: String,
        actual: String,
    },
    SessionDisconnected,
    Inconclusive(TuiInconclusive),
}

impl From<TuiInconclusive> for TuiError {
    fn from(value: TuiInconclusive) -> Self {
        Self::Inconclusive(value)
    }
}

impl fmt::Display for TuiError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::StaleGeneration {
                current_generation,
                received_generation,
            } => write!(
                f,
                "stale publication generation {received_generation} < current {current_generation}"
            ),
            Self::StaleDocumentVersion {
                current_version,
                received_version,
            } => write!(
                f,
                "stale document version {received_version} < current {current_version}"
            ),
            Self::EpochMismatch { expected, actual } => {
                write!(
                    f,
                    "toolchain epoch mismatch: expected {expected}, got {actual}"
                )
            }
            Self::SessionMismatch { expected, actual } => {
                write!(
                    f,
                    "lantern session mismatch: expected `{expected}`, got `{actual}`"
                )
            }
            Self::SessionDisconnected => write!(f, "lantern RPC session disconnected"),
            Self::Inconclusive(reason) => write!(f, "tui operation inconclusive: {reason}"),
        }
    }
}

/// Authoritative verification grade displayed in the terminal InfoView (§16.4).
///
/// Anti-promotion law: a snapshot can earn `Verified` ONLY when
/// `panel.provisional == false` AND `binding.receipt_digest.is_some()` AND
/// the session is connected at the current generation & epoch!
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum DisplayGrade {
    Provisional,
    Verified,
}

impl fmt::Display for DisplayGrade {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Provisional => write!(f, "provisional"),
            Self::Verified => write!(f, "verified"),
        }
    }
}

/// Lantern snapshot identity binding carried by every terminal InfoView update
/// so terminal and editor views provably share one immutable snapshot truth (§16.4).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SnapshotBinding {
    pub session_id: String,
    pub document_uri: String,
    pub document_version: u64,
    pub publication_generation: u64,
    pub request_id: u64,
    pub snapshot_id: u64,
    pub epoch: u64,
    pub logical_root: [u8; 32],
    /// Non-`None` iff the goal state was kernel-checked at this snapshot.
    pub receipt_digest: Option<[u8; 32]>,
}

/// Severity of a diagnostic displayed in the InfoView.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum DiagnosticSeverity {
    Error,
    Warning,
    Info,
    Hint,
}

impl fmt::Display for DiagnosticSeverity {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Error => write!(f, "error"),
            Self::Warning => write!(f, "warning"),
            Self::Info => write!(f, "info"),
            Self::Hint => write!(f, "hint"),
        }
    }
}

/// A single diagnostic attached to a snapshot view.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TuiDiagnostic {
    pub severity: DiagnosticSeverity,
    pub line: u32,
    pub column: u32,
    pub message: String,
}

/// OQ-7 widget-fidelity grade (§16.4): unsupported/exploratory widgets NEVER
/// execute untrusted code and NEVER silently vanish — they render an explicit
/// bounded fallback projection.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum WidgetGrade {
    /// Fully supported native terminal/text projection.
    NativeText,
    /// Partial projection degraded safely for terminal rendering.
    GradedFallback { reason: String },
    /// Unsupported exploratory/JS widget rendered as an honest summary card.
    Unsupported { reason: String },
}

impl WidgetGrade {
    pub const fn label(&self) -> &'static str {
        match self {
            Self::NativeText => "native",
            Self::GradedFallback { .. } => "graded-fallback",
            Self::Unsupported { .. } => "unsupported-fallback",
        }
    }
}

/// A bounded widget projection attached to the terminal InfoView.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WidgetProjection {
    pub widget_id: String,
    pub widget_kind: String,
    pub grade: WidgetGrade,
    pub lines: Vec<String>,
}

/// Snapshot-bound terminal InfoView state machine enforcing generation
/// monotonicity, epoch agreement, reconnect/release lifecycle, and
/// provisional-vs-verified display grading (§16.4).
#[derive(Debug, Clone)]
pub struct InfoViewSessionState {
    expected_epoch: u64,
    connected: bool,
    current_session_id: Option<String>,
    current_document_version: u64,
    current_generation: u64,
    active_binding: Option<SnapshotBinding>,
    active_panel: Option<GoalsPanel>,
    active_diagnostics: Vec<TuiDiagnostic>,
    active_widgets: Vec<WidgetProjection>,
    active_grade: DisplayGrade,
    released_snapshots: Vec<u64>,
}

impl InfoViewSessionState {
    pub fn new(expected_epoch: u64) -> Self {
        Self {
            expected_epoch,
            connected: true,
            current_session_id: None,
            current_document_version: 0,
            current_generation: 0,
            active_binding: None,
            active_panel: None,
            active_diagnostics: Vec::new(),
            active_widgets: Vec::new(),
            active_grade: DisplayGrade::Provisional,
            released_snapshots: Vec::new(),
        }
    }

    pub fn is_connected(&self) -> bool {
        self.connected
    }

    pub fn current_generation(&self) -> u64 {
        self.current_generation
    }

    pub fn current_document_version(&self) -> u64 {
        self.current_document_version
    }

    pub fn active_binding(&self) -> Option<&SnapshotBinding> {
        self.active_binding.as_ref()
    }

    pub fn active_panel(&self) -> Option<&GoalsPanel> {
        self.active_panel.as_ref()
    }

    pub fn active_diagnostics(&self) -> &[TuiDiagnostic] {
        &self.active_diagnostics
    }

    pub fn active_widgets(&self) -> &[WidgetProjection] {
        &self.active_widgets
    }

    pub fn active_grade(&self) -> DisplayGrade {
        self.active_grade
    }

    /// Snapshots explicitly released upon replacement, disconnect, or shutdown.
    pub fn released_snapshots(&self) -> &[u64] {
        &self.released_snapshots
    }

    /// Handle daemon disconnect: immediately drops `Verified` display status
    /// back to `Provisional`, releases the active snapshot handle, and refuses
    /// stale updates until [`Self::reconnect`].
    pub fn mark_disconnected(&mut self) {
        self.connected = false;
        self.active_grade = DisplayGrade::Provisional;
        if let Some(binding) = self.active_binding.take() {
            self.released_snapshots.push(binding.snapshot_id);
        }
    }

    /// Reconnect to a (possibly restarted) Lantern daemon session at `new_epoch`.
    /// Releases any previously active snapshot and clears stale session state.
    pub fn reconnect(&mut self, new_session_id: impl Into<String>, new_epoch: u64) {
        if let Some(binding) = self.active_binding.take() {
            self.released_snapshots.push(binding.snapshot_id);
        }
        self.active_panel = None;
        self.active_diagnostics.clear();
        self.active_widgets.clear();
        self.connected = true;
        self.expected_epoch = new_epoch;
        self.current_session_id = Some(new_session_id.into());
        // Reset monotonic counters for the new daemon session cleanly.
        self.current_document_version = 0;
        self.current_generation = 0;
        self.active_grade = DisplayGrade::Provisional;
    }

    /// Release the currently pinned snapshot cleanly (e.g., on client exit).
    pub fn release_active_snapshot(&mut self) -> Option<u64> {
        let released = self.active_binding.take().map(|b| b.snapshot_id);
        if let Some(id) = released {
            self.released_snapshots.push(id);
        }
        self.active_panel = None;
        self.active_diagnostics.clear();
        self.active_widgets.clear();
        self.active_grade = DisplayGrade::Provisional;
        released
    }

    /// Validate and apply a new Lantern snapshot update.
    ///
    /// Enforces:
    /// 1. Session must be connected;
    /// 2. `binding.epoch == self.expected_epoch` (else `EpochMismatch`);
    /// 3. `binding.publication_generation >= self.current_generation` (else `StaleGeneration`);
    /// 4. `binding.document_version >= self.current_document_version` (else `StaleDocumentVersion`);
    /// 5. Anti-promotion law: `DisplayGrade::Verified` ONLY when `!panel.provisional`
    ///    AND `binding.receipt_digest.is_some()`!
    /// 6. Releases the previously held `snapshot_id` automatically on swap.
    pub fn apply_update(
        &mut self,
        binding: SnapshotBinding,
        panel: GoalsPanel,
        mut diagnostics: Vec<TuiDiagnostic>,
        widgets: Vec<WidgetProjection>,
    ) -> Result<DisplayGrade, TuiError> {
        if !self.connected {
            return Err(TuiError::SessionDisconnected);
        }
        if binding.epoch != self.expected_epoch {
            return Err(TuiError::EpochMismatch {
                expected: self.expected_epoch,
                actual: binding.epoch,
            });
        }
        if let Some(ref expected_sid) = self.current_session_id
            && &binding.session_id != expected_sid
        {
            return Err(TuiError::SessionMismatch {
                expected: expected_sid.clone(),
                actual: binding.session_id,
            });
        }
        if binding.publication_generation < self.current_generation {
            return Err(TuiError::StaleGeneration {
                current_generation: self.current_generation,
                received_generation: binding.publication_generation,
            });
        }
        if binding.document_version < self.current_document_version {
            return Err(TuiError::StaleDocumentVersion {
                current_version: self.current_document_version,
                received_version: binding.document_version,
            });
        }

        // Anti-promotion law: provisional panels OR snapshots without a kernel
        // receipt can NEVER display as Verified.
        let grade = if !panel.provisional && binding.receipt_digest.is_some() {
            DisplayGrade::Verified
        } else {
            DisplayGrade::Provisional
        };

        // Deterministic diagnostic ordering (severity, line, col, message).
        diagnostics.sort_by(|a, b| {
            a.severity
                .cmp(&b.severity)
                .then_with(|| a.line.cmp(&b.line))
                .then_with(|| a.column.cmp(&b.column))
                .then_with(|| a.message.cmp(&b.message))
        });

        if let Some(prev) = self.active_binding.take()
            && prev.snapshot_id != binding.snapshot_id
        {
            self.released_snapshots.push(prev.snapshot_id);
        }

        self.current_session_id = Some(binding.session_id.clone());
        self.current_generation = binding.publication_generation;
        self.current_document_version = binding.document_version;
        self.active_binding = Some(binding);
        self.active_panel = Some(panel);
        self.active_diagnostics = diagnostics;
        self.active_widgets = widgets;
        self.active_grade = grade;

        Ok(grade)
    }

    /// Helper to verify whether a candidate `Name` is the current cursor target.
    pub fn cursor_name(&self) -> Option<&Name> {
        self.active_panel
            .as_ref()
            .and_then(|p| p.cursor_name.as_ref())
    }
}
