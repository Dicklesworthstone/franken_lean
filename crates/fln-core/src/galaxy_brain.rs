//! Deterministic, `std`-only **Galaxy-Brain Transparency Card** schema
//! (bead `fln-rc1218-bridge-program-gtxv.59`, plan S10).
//!
//! Every adaptive, statistical, algebraic, or diagnostic controller across
//! FrankenLean emits opt-in [`GalaxyBrainCard`] records through this rank-0
//! schema so humans and AI agents can inspect *why* any decision fired and
//! exactly what counterfactual perturbation would flip it.
//!
//! ## Structural & Safety Laws
//! - `#![forbid(unsafe_code)]` (inherited from `fln-core`) and **zero external
//!   dependencies** (`std`-only), preserving `fln-kernel`'s TCB closure.
//! - Every card enforces all **5 mandatory fields** at construction:
//!   1. `equation` — exact mathematical/control rule,
//!   2. `substituted` — exact rule with live observed values substituted,
//!   3. `intuition` — plain-English explanation of what fired and why,
//!   4. `assumptions` — non-empty list of active modeling/runtime assumptions,
//!   5. `counterfactual` — concrete perturbation that flips the decision.
//! - **FL-INV-07 budget safety:** [`GalaxyBrainCollector`] enforces explicit
//!   `max_cards_per_run` and `max_card_bytes` caps without panicking, tracks
//!   `cards_truncated`, and performs an O(1) no-op (without evaluating lazy
//!   closures) when disabled.
//! - **FL-INV-01 schedule independence:** [`GalaxyBrainReport`] canonically
//!   sorts cards by `(card_kind, id)` and keys by `BTreeMap` order so parallel
//!   producers across `{1, 8, 32}` threads emit byte-identical JSON.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::{self, Write as _};

/// Canonical schema identifier for a single serialized [`GalaxyBrainCard`].
pub const GALAXY_BRAIN_CARD_SCHEMA: &str = "fln.galaxy-brain-card/1";

/// Canonical schema identifier for a serialized [`GalaxyBrainReport`].
pub const GALAXY_BRAIN_REPORT_SCHEMA: &str = "fln.galaxy-brain-report/1";

/// Default maximum cards retained per run under FL-INV-07 budgeting.
pub const DEFAULT_MAX_CARDS_PER_RUN: usize = 32;

/// Default maximum serialized JSON bytes per individual card.
pub const DEFAULT_MAX_CARD_BYTES: usize = 16 * 1024;

/// Closed inventory of all 10 FrankenLean Galaxy-Brain transparency card kinds.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub enum GalaxyBrainCardKind {
    /// Distributional/tail risk gate (e-processes, CVaR/EVT, worst-case loss).
    RobustRisk,
    /// Hamilton-Jacobi-Isaacs / Lyapunov viability & headroom boundary.
    HjiViability,
    /// Conformal risk-control abort/timeout calibration budget.
    ConformalBudget,
    /// Čech H^1 sheaf cocycle or merge coherence obstruction witness.
    ObstructionWitness,
    /// Certified rewrite / e-graph / FIR / stencil equivalence witness.
    RewriteCert,
    /// BOCPD changepoint or controller fallback regime transition.
    RegimeTransition,
    /// Pearl `do`-calculus interventional causal blame / counterfactual effect.
    CausalEffect,
    /// EXP3/Hedge no-regret solver portfolio allocation dashboard.
    RegretDashboard,
    /// MDL TSLP compression / information-theoretic or probe budget accounting.
    InfoBudget,
    /// Grothendieck descent / shadow-price CAS / optimal build transport plan.
    TransportPlan,
}

impl GalaxyBrainCardKind {
    /// All 10 canonical card kinds in deterministic enum order.
    pub const ALL: [Self; 10] = [
        Self::RobustRisk,
        Self::HjiViability,
        Self::ConformalBudget,
        Self::ObstructionWitness,
        Self::RewriteCert,
        Self::RegimeTransition,
        Self::CausalEffect,
        Self::RegretDashboard,
        Self::InfoBudget,
        Self::TransportPlan,
    ];

    /// Stable snake_case wire tag used in canonical JSON and CLI output.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::RobustRisk => "robust_risk",
            Self::HjiViability => "hji_viability",
            Self::ConformalBudget => "conformal_budget",
            Self::ObstructionWitness => "obstruction_witness",
            Self::RewriteCert => "rewrite_cert",
            Self::RegimeTransition => "regime_transition",
            Self::CausalEffect => "causal_effect",
            Self::RegretDashboard => "regret_dashboard",
            Self::InfoBudget => "info_budget",
            Self::TransportPlan => "transport_plan",
        }
    }

    /// Parse a canonical wire tag back into a [`GalaxyBrainCardKind`].
    #[must_use]
    pub fn parse(tag: &str) -> Option<Self> {
        match tag {
            "robust_risk" => Some(Self::RobustRisk),
            "hji_viability" => Some(Self::HjiViability),
            "conformal_budget" => Some(Self::ConformalBudget),
            "obstruction_witness" => Some(Self::ObstructionWitness),
            "rewrite_cert" => Some(Self::RewriteCert),
            "regime_transition" => Some(Self::RegimeTransition),
            "causal_effect" => Some(Self::CausalEffect),
            "regret_dashboard" => Some(Self::RegretDashboard),
            "info_budget" => Some(Self::InfoBudget),
            "transport_plan" => Some(Self::TransportPlan),
            _ => None,
        }
    }
}

impl fmt::Display for GalaxyBrainCardKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Typed, JSON-canonical scalar value stored in [`GalaxyBrainCard::values`].
#[derive(Clone, Debug, PartialEq)]
pub enum GalaxyBrainValue {
    Bool(bool),
    Int(i64),
    Uint(u64),
    /// Guaranteed finite (`is_finite() == true`) so canonical JSON never emits NaN/Inf.
    Float(f64),
    Text(String),
}

impl GalaxyBrainValue {
    /// Construct a finite floating-point scalar, rejecting NaN and ±Infinity.
    pub fn float(value: f64) -> Result<Self, GalaxyBrainError> {
        if !value.is_finite() {
            return Err(GalaxyBrainError::non_finite(value));
        }
        // Canonicalize -0.0 to 0.0 for cross-platform bit-identical JSON.
        let normalized = if value == 0.0 { 0.0 } else { value };
        Ok(Self::Float(normalized))
    }

    fn write_json(&self, out: &mut String) {
        match self {
            Self::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
            Self::Int(n) => {
                let _ = write!(out, "{n}");
            }
            Self::Uint(n) => {
                let _ = write!(out, "{n}");
            }
            Self::Float(x) => {
                let normalized = if *x == 0.0 { 0.0 } else { *x };
                let s = format!("{normalized}");
                out.push_str(&s);
                if !s.contains('.') && !s.contains('e') && !s.contains('E') {
                    out.push_str(".0");
                }
            }
            Self::Text(s) => write_json_string(out, s),
        }
    }
}

/// Validation and codec errors for Galaxy-Brain cards and reports.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum GalaxyBrainError {
    MissingRequiredField {
        field: &'static str,
    },
    EmptyAssumptionEntry {
        index: usize,
    },
    EmptyValueKey,
    EmptyEvidenceLink {
        index: usize,
    },
    NonFiniteFloat {
        value: u64_bits_or_str,
    },
    InvalidJson {
        offset: usize,
        message: String,
    },
    UnknownSchema {
        found: String,
        expected: &'static str,
    },
    UnknownCardKind {
        found: String,
    },
}

// Keep `GalaxyBrainError` `Eq + PartialEq` cleanly by representing non-finite float bit pattern.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct NonFiniteFloatBits(pub u64);

#[allow(non_camel_case_types)]
pub type u64_bits_or_str = NonFiniteFloatBits;

impl GalaxyBrainError {
    #[must_use]
    pub fn non_finite(value: f64) -> Self {
        Self::NonFiniteFloat {
            value: NonFiniteFloatBits(value.to_bits()),
        }
    }
}

impl fmt::Display for GalaxyBrainError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::MissingRequiredField { field } => {
                write!(
                    f,
                    "galaxy-brain card missing required non-empty field `{field}`"
                )
            }
            Self::EmptyAssumptionEntry { index } => {
                write!(f, "galaxy-brain card assumption[{index}] must be non-empty")
            }
            Self::EmptyValueKey => {
                write!(
                    f,
                    "galaxy-brain card `values` map cannot contain an empty key"
                )
            }
            Self::EmptyEvidenceLink { index } => {
                write!(
                    f,
                    "galaxy-brain card evidence_links[{index}] must be non-empty"
                )
            }
            Self::NonFiniteFloat { value } => {
                write!(
                    f,
                    "galaxy-brain card float value must be finite (bits=0x{:016x})",
                    value.0
                )
            }
            Self::InvalidJson { offset, message } => {
                write!(f, "invalid galaxy-brain JSON at byte {offset}: {message}")
            }
            Self::UnknownSchema { found, expected } => {
                write!(
                    f,
                    "unexpected galaxy-brain schema `{found}` (expected `{expected}`)"
                )
            }
            Self::UnknownCardKind { found } => {
                write!(f, "unknown galaxy-brain card_kind `{found}`")
            }
        }
    }
}

impl std::error::Error for GalaxyBrainError {}

/// Unvalidated input bundle passed to [`GalaxyBrainCard::new`].
#[derive(Clone, Debug)]
pub struct GalaxyBrainCardInput {
    pub id: String,
    pub title: String,
    pub card_kind: GalaxyBrainCardKind,
    pub equation: String,
    pub substituted: String,
    pub values: BTreeMap<String, GalaxyBrainValue>,
    pub intuition: String,
    pub assumptions: Vec<String>,
    pub counterfactual: String,
    pub evidence_links: Vec<String>,
}

/// Validated, immutable, deterministically serializable Galaxy-Brain card.
///
/// Construction goes exclusively through [`GalaxyBrainCard::new`] or
/// [`GalaxyBrainCard::from_canonical_json`], making it impossible to emit an
/// opaque card missing any of the 5 mandatory fields.
#[derive(Clone, Debug, PartialEq)]
pub struct GalaxyBrainCard {
    id: String,
    title: String,
    card_kind: GalaxyBrainCardKind,
    equation: String,
    substituted: String,
    values: BTreeMap<String, GalaxyBrainValue>,
    intuition: String,
    assumptions: Vec<String>,
    counterfactual: String,
    evidence_links: Vec<String>,
}

impl GalaxyBrainCard {
    /// Validate and construct a [`GalaxyBrainCard`].
    pub fn new(input: GalaxyBrainCardInput) -> Result<Self, GalaxyBrainError> {
        let id = require_non_empty("id", input.id)?;
        let title = require_non_empty("title", input.title)?;
        let equation = require_non_empty("equation", input.equation)?;
        let substituted = require_non_empty("substituted", input.substituted)?;
        let intuition = require_non_empty("intuition", input.intuition)?;
        let counterfactual = require_non_empty("counterfactual", input.counterfactual)?;

        if input.assumptions.is_empty() {
            return Err(GalaxyBrainError::MissingRequiredField {
                field: "assumptions",
            });
        }
        let mut assumptions = Vec::with_capacity(input.assumptions.len());
        for (index, raw) in input.assumptions.into_iter().enumerate() {
            let trimmed = raw.trim();
            if trimmed.is_empty() {
                return Err(GalaxyBrainError::EmptyAssumptionEntry { index });
            }
            assumptions.push(trimmed.to_owned());
        }

        let mut values = BTreeMap::new();
        for (raw_key, val) in input.values {
            let key = raw_key.trim();
            if key.is_empty() {
                return Err(GalaxyBrainError::EmptyValueKey);
            }
            let checked_val = match val {
                GalaxyBrainValue::Float(x) => {
                    GalaxyBrainValue::float(x).map_err(|_| GalaxyBrainError::non_finite(x))?
                }
                other => other,
            };
            values.insert(key.to_owned(), checked_val);
        }

        let mut link_set = BTreeSet::new();
        for (index, raw_link) in input.evidence_links.into_iter().enumerate() {
            let trimmed = raw_link.trim();
            if trimmed.is_empty() {
                return Err(GalaxyBrainError::EmptyEvidenceLink { index });
            }
            link_set.insert(trimmed.to_owned());
        }
        let evidence_links: Vec<String> = link_set.into_iter().collect();

        Ok(Self {
            id,
            title,
            card_kind: input.card_kind,
            equation,
            substituted,
            values,
            intuition,
            assumptions,
            counterfactual,
            evidence_links,
        })
    }

    #[must_use]
    pub fn id(&self) -> &str {
        &self.id
    }

    #[must_use]
    pub fn title(&self) -> &str {
        &self.title
    }

    #[must_use]
    pub const fn card_kind(&self) -> GalaxyBrainCardKind {
        self.card_kind
    }

    #[must_use]
    pub fn equation(&self) -> &str {
        &self.equation
    }

    #[must_use]
    pub fn substituted(&self) -> &str {
        &self.substituted
    }

    #[must_use]
    pub fn values(&self) -> &BTreeMap<String, GalaxyBrainValue> {
        &self.values
    }

    #[must_use]
    pub fn intuition(&self) -> &str {
        &self.intuition
    }

    #[must_use]
    pub fn assumptions(&self) -> &[String] {
        &self.assumptions
    }

    #[must_use]
    pub fn counterfactual(&self) -> &str {
        &self.counterfactual
    }

    #[must_use]
    pub fn evidence_links(&self) -> &[String] {
        &self.evidence_links
    }

    /// Serialize this card to deterministic, single-line canonical JSON.
    #[must_use]
    pub fn to_canonical_json(&self) -> String {
        let mut out = String::with_capacity(512);
        self.write_canonical_json(&mut out);
        out
    }

    fn write_canonical_json(&self, out: &mut String) {
        out.push('{');
        out.push_str("\"assumptions\":[");
        for (i, item) in self.assumptions.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            write_json_string(out, item);
        }
        out.push_str("],\"card_kind\":");
        write_json_string(out, self.card_kind.as_str());
        out.push_str(",\"counterfactual\":");
        write_json_string(out, &self.counterfactual);
        out.push_str(",\"equation\":");
        write_json_string(out, &self.equation);
        out.push_str(",\"evidence_links\":[");
        for (i, link) in self.evidence_links.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            write_json_string(out, link);
        }
        out.push_str("],\"id\":");
        write_json_string(out, &self.id);
        out.push_str(",\"intuition\":");
        write_json_string(out, &self.intuition);
        out.push_str(",\"schema\":");
        write_json_string(out, GALAXY_BRAIN_CARD_SCHEMA);
        out.push_str(",\"substituted\":");
        write_json_string(out, &self.substituted);
        out.push_str(",\"title\":");
        write_json_string(out, &self.title);
        out.push_str(",\"values\":{");
        for (i, (k, v)) in self.values.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            write_json_string(out, k);
            out.push(':');
            v.write_json(out);
        }
        out.push_str("}}");
    }

    /// Parse and validate a [`GalaxyBrainCard`] from canonical JSON.
    pub fn from_canonical_json(input: &str) -> Result<Self, GalaxyBrainError> {
        let mut parser = JsonParser::new(input);
        let value = parser.parse_value()?;
        parser.expect_eof()?;
        Self::from_json_value(value)
    }

    fn from_json_value(value: JsonValue) -> Result<Self, GalaxyBrainError> {
        let mut map = match value {
            JsonValue::Object(map) => map,
            _ => {
                return Err(GalaxyBrainError::InvalidJson {
                    offset: 0,
                    message: "expected JSON object for GalaxyBrainCard".to_owned(),
                });
            }
        };
        let schema = take_string(&mut map, "schema")?;
        if schema != GALAXY_BRAIN_CARD_SCHEMA {
            return Err(GalaxyBrainError::UnknownSchema {
                found: schema,
                expected: GALAXY_BRAIN_CARD_SCHEMA,
            });
        }
        let id = take_string(&mut map, "id")?;
        let title = take_string(&mut map, "title")?;
        let kind_str = take_string(&mut map, "card_kind")?;
        let card_kind = GalaxyBrainCardKind::parse(&kind_str)
            .ok_or(GalaxyBrainError::UnknownCardKind { found: kind_str })?;
        let equation = take_string(&mut map, "equation")?;
        let substituted = take_string(&mut map, "substituted")?;
        let intuition = take_string(&mut map, "intuition")?;
        let counterfactual = take_string(&mut map, "counterfactual")?;
        let assumptions = take_string_array(&mut map, "assumptions")?;
        let evidence_links = match map.remove("evidence_links") {
            Some(v) => json_value_to_string_array(v, "evidence_links")?,
            None => Vec::new(),
        };
        let values = match map.remove("values") {
            Some(JsonValue::Object(obj)) => {
                let mut out = BTreeMap::new();
                for (k, v) in obj {
                    out.insert(k, json_value_to_scalar(v)?);
                }
                out
            }
            Some(_) => {
                return Err(GalaxyBrainError::InvalidJson {
                    offset: 0,
                    message: "`values` must be a JSON object".to_owned(),
                });
            }
            None => BTreeMap::new(),
        };

        Self::new(GalaxyBrainCardInput {
            id,
            title,
            card_kind,
            equation,
            substituted,
            values,
            intuition,
            assumptions,
            counterfactual,
            evidence_links,
        })
    }

    /// Render a compact, human-readable transparency block for CLI `--galaxy-brain`.
    #[must_use]
    pub fn render_human(&self) -> String {
        let mut out = String::new();
        let _ = writeln!(
            out,
            "  [galaxy-brain:{}] {} ({})",
            self.card_kind, self.title, self.id
        );
        let _ = writeln!(out, "    equation:       {}", self.equation);
        let _ = writeln!(out, "    substituted:    {}", self.substituted);
        let _ = writeln!(out, "    intuition:      {}", self.intuition);
        let _ = writeln!(out, "    assumptions:    {}", self.assumptions.join("; "));
        let _ = writeln!(out, "    counterfactual: {}", self.counterfactual);
        if !self.evidence_links.is_empty() {
            let _ = writeln!(
                out,
                "    evidence:       {}",
                self.evidence_links.join(", ")
            );
        }
        out
    }
}

/// FL-INV-07 configuration controlling opt-in Galaxy-Brain emission and caps.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct GalaxyBrainConfig {
    /// Disabled by default for literal zero overhead and byte-identical CLI defaults.
    pub enabled: bool,
    /// Maximum number of cards retained in one run (`0` truncates all cards cleanly).
    pub max_cards_per_run: usize,
    /// Maximum serialized JSON byte size permitted per individual card.
    pub max_card_bytes: usize,
}

impl Default for GalaxyBrainConfig {
    fn default() -> Self {
        Self::disabled()
    }
}

impl GalaxyBrainConfig {
    /// Default zero-overhead disabled configuration (`--galaxy-brain=off`).
    #[must_use]
    pub const fn disabled() -> Self {
        Self {
            enabled: false,
            max_cards_per_run: DEFAULT_MAX_CARDS_PER_RUN,
            max_card_bytes: DEFAULT_MAX_CARD_BYTES,
        }
    }

    /// Standard opt-in enabled configuration (`--galaxy-brain`).
    #[must_use]
    pub const fn enabled_default() -> Self {
        Self {
            enabled: true,
            max_cards_per_run: DEFAULT_MAX_CARDS_PER_RUN,
            max_card_bytes: DEFAULT_MAX_CARD_BYTES,
        }
    }
}

/// Outcome of attempting to record one card into a [`GalaxyBrainCollector`].
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PushOutcome {
    /// Collector is disabled; closure/card was not recorded.
    Disabled,
    /// Card was accepted within budget.
    Recorded,
    /// Card exceeded `max_cards_per_run`; `cards_truncated` incremented.
    TruncatedCardCap,
    /// Card serialized length exceeded `max_card_bytes`; `cards_truncated` incremented.
    TruncatedByteBudget,
}

/// Bounded FL-INV-07 collector accumulating Galaxy-Brain cards for one invocation.
#[derive(Clone, Debug)]
pub struct GalaxyBrainCollector {
    config: GalaxyBrainConfig,
    cards: Vec<GalaxyBrainCard>,
    cards_truncated: usize,
    bytes_used: usize,
}

impl GalaxyBrainCollector {
    #[must_use]
    pub fn new(config: GalaxyBrainConfig) -> Self {
        let cap = if config.enabled {
            config.max_cards_per_run.min(DEFAULT_MAX_CARDS_PER_RUN)
        } else {
            0
        };
        Self {
            config,
            cards: Vec::with_capacity(cap),
            cards_truncated: 0,
            bytes_used: 0,
        }
    }

    #[must_use]
    pub const fn is_enabled(&self) -> bool {
        self.config.enabled
    }

    #[must_use]
    pub const fn config(&self) -> GalaxyBrainConfig {
        self.config
    }

    #[must_use]
    pub const fn cards_truncated(&self) -> usize {
        self.cards_truncated
    }

    #[must_use]
    pub const fn bytes_used(&self) -> usize {
        self.bytes_used
    }

    /// Push a pre-built card while enforcing FL-INV-07 card count and byte caps.
    pub fn push(&mut self, card: GalaxyBrainCard) -> PushOutcome {
        if !self.config.enabled {
            return PushOutcome::Disabled;
        }
        if self.cards.len() >= self.config.max_cards_per_run {
            self.cards_truncated = self.cards_truncated.saturating_add(1);
            return PushOutcome::TruncatedCardCap;
        }
        let card_bytes = card.to_canonical_json().len();
        if card_bytes > self.config.max_card_bytes {
            self.cards_truncated = self.cards_truncated.saturating_add(1);
            return PushOutcome::TruncatedByteBudget;
        }
        self.bytes_used = self.bytes_used.saturating_add(card_bytes);
        self.cards.push(card);
        PushOutcome::Recorded
    }

    /// Zero-overhead lazy push: closure `build` is NOT invoked when disabled
    /// or when `max_cards_per_run` is already reached.
    pub fn push_lazy<F>(&mut self, build: F) -> Result<PushOutcome, GalaxyBrainError>
    where
        F: FnOnce() -> Result<GalaxyBrainCard, GalaxyBrainError>,
    {
        if !self.config.enabled {
            return Ok(PushOutcome::Disabled);
        }
        if self.cards.len() >= self.config.max_cards_per_run {
            self.cards_truncated = self.cards_truncated.saturating_add(1);
            return Ok(PushOutcome::TruncatedCardCap);
        }
        let card = build()?;
        Ok(self.push(card))
    }

    /// Finalize into a canonically sorted [`GalaxyBrainReport`] (FL-INV-01).
    #[must_use]
    pub fn finish(mut self) -> GalaxyBrainReport {
        self.cards
            .sort_by(|a, b| a.card_kind.cmp(&b.card_kind).then_with(|| a.id.cmp(&b.id)));
        GalaxyBrainReport {
            enabled: self.config.enabled,
            cards: self.cards,
            cards_truncated: self.cards_truncated,
        }
    }
}

/// Finalized, schedule-independent collection of Galaxy-Brain cards for one run.
#[derive(Clone, Debug, PartialEq)]
pub struct GalaxyBrainReport {
    pub enabled: bool,
    pub cards: Vec<GalaxyBrainCard>,
    pub cards_truncated: usize,
}

impl GalaxyBrainReport {
    /// Construct a finalized, canonically sorted report from cards and truncation count.
    #[must_use]
    pub fn from_parts(
        enabled: bool,
        mut cards: Vec<GalaxyBrainCard>,
        cards_truncated: usize,
    ) -> Self {
        cards.sort_by(|a, b| a.card_kind.cmp(&b.card_kind).then_with(|| a.id.cmp(&b.id)));
        Self {
            enabled,
            cards,
            cards_truncated,
        }
    }

    /// Serialize this report to deterministic single-line canonical JSON.
    #[must_use]
    pub fn to_canonical_json(&self) -> String {
        let mut out = String::with_capacity(256 + self.cards.len() * 256);
        out.push_str("{\"cards\":[");
        for (i, card) in self.cards.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            card.write_canonical_json(&mut out);
        }
        out.push_str("],\"cards_truncated\":");
        let _ = write!(out, "{}", self.cards_truncated);
        out.push_str(",\"enabled\":");
        out.push_str(if self.enabled { "true" } else { "false" });
        out.push_str(",\"schema\":");
        write_json_string(&mut out, GALAXY_BRAIN_REPORT_SCHEMA);
        out.push('}');
        out
    }

    /// Parse and validate a [`GalaxyBrainReport`] from canonical JSON.
    pub fn from_canonical_json(input: &str) -> Result<Self, GalaxyBrainError> {
        let mut parser = JsonParser::new(input);
        let value = parser.parse_value()?;
        parser.expect_eof()?;
        let mut map = match value {
            JsonValue::Object(m) => m,
            _ => {
                return Err(GalaxyBrainError::InvalidJson {
                    offset: 0,
                    message: "expected JSON object for GalaxyBrainReport".to_owned(),
                });
            }
        };
        let schema = take_string(&mut map, "schema")?;
        if schema != GALAXY_BRAIN_REPORT_SCHEMA {
            return Err(GalaxyBrainError::UnknownSchema {
                found: schema,
                expected: GALAXY_BRAIN_REPORT_SCHEMA,
            });
        }
        let enabled = match map.remove("enabled") {
            Some(JsonValue::Bool(b)) => b,
            _ => {
                return Err(GalaxyBrainError::InvalidJson {
                    offset: 0,
                    message: "expected boolean `enabled` field".to_owned(),
                });
            }
        };
        let cards_truncated = match map.remove("cards_truncated") {
            Some(JsonValue::Uint(n)) => {
                usize::try_from(n).map_err(|_| GalaxyBrainError::InvalidJson {
                    offset: 0,
                    message: "`cards_truncated` overflows usize".to_owned(),
                })?
            }
            _ => {
                return Err(GalaxyBrainError::InvalidJson {
                    offset: 0,
                    message: "expected unsigned integer `cards_truncated` field".to_owned(),
                });
            }
        };
        let cards = match map.remove("cards") {
            Some(JsonValue::Array(items)) => {
                let mut parsed = Vec::with_capacity(items.len());
                for item in items {
                    parsed.push(GalaxyBrainCard::from_json_value(item)?);
                }
                parsed
            }
            _ => {
                return Err(GalaxyBrainError::InvalidJson {
                    offset: 0,
                    message: "expected array `cards` field".to_owned(),
                });
            }
        };
        Ok(Self::from_parts(enabled, cards, cards_truncated))
    }

    /// Render a human-readable section for CLI output; returns empty string when disabled.
    #[must_use]
    pub fn render_human(&self) -> String {
        if !self.enabled {
            return String::new();
        }
        let mut out = String::new();
        let _ = writeln!(
            out,
            "galaxy-brain transparency ({} card(s), {} truncated):",
            self.cards.len(),
            self.cards_truncated
        );
        for card in &self.cards {
            out.push_str(&card.render_human());
        }
        out
    }
}

fn require_non_empty(field: &'static str, raw: String) -> Result<String, GalaxyBrainError> {
    let trimmed = raw.trim();
    if trimmed.is_empty() {
        return Err(GalaxyBrainError::MissingRequiredField { field });
    }
    Ok(trimmed.to_owned())
}

fn write_json_string(out: &mut String, s: &str) {
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\x08' => out.push_str("\\b"),
            '\x0c' => out.push_str("\\f"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
}

// ---------------------------------------------------------------------------
// Minimal, pure-`std`, zero-dependency JSON parser for lossless round-trips.
// ---------------------------------------------------------------------------

#[derive(Debug)]
enum JsonValue {
    Bool(bool),
    Int(i64),
    Uint(u64),
    Float(f64),
    String(String),
    Array(Vec<JsonValue>),
    Object(BTreeMap<String, JsonValue>),
}

struct JsonParser<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> JsonParser<'a> {
    const fn new(input: &'a str) -> Self {
        Self {
            bytes: input.as_bytes(),
            pos: 0,
        }
    }

    fn skip_ws(&mut self) {
        while self.pos < self.bytes.len() {
            match self.bytes[self.pos] {
                b' ' | b'\n' | b'\r' | b'\t' => self.pos += 1,
                _ => break,
            }
        }
    }

    fn expect_eof(&mut self) -> Result<(), GalaxyBrainError> {
        self.skip_ws();
        if self.pos == self.bytes.len() {
            Ok(())
        } else {
            Err(GalaxyBrainError::InvalidJson {
                offset: self.pos,
                message: "trailing bytes after JSON value".to_owned(),
            })
        }
    }

    fn parse_value(&mut self) -> Result<JsonValue, GalaxyBrainError> {
        self.skip_ws();
        let Some(&b) = self.bytes.get(self.pos) else {
            return Err(GalaxyBrainError::InvalidJson {
                offset: self.pos,
                message: "unexpected end of input".to_owned(),
            });
        };
        match b {
            b'{' => self.parse_object(),
            b'[' => self.parse_array(),
            b'"' => self.parse_string().map(JsonValue::String),
            b't' => self.consume_lit(b"true", JsonValue::Bool(true)),
            b'f' => self.consume_lit(b"false", JsonValue::Bool(false)),
            b'-' | b'0'..=b'9' => self.parse_number(),
            _ => Err(GalaxyBrainError::InvalidJson {
                offset: self.pos,
                message: format!("unexpected byte 0x{b:02x}"),
            }),
        }
    }

    fn consume_lit(&mut self, lit: &[u8], val: JsonValue) -> Result<JsonValue, GalaxyBrainError> {
        if self.bytes.get(self.pos..self.pos + lit.len()) == Some(lit) {
            self.pos += lit.len();
            Ok(val)
        } else {
            Err(GalaxyBrainError::InvalidJson {
                offset: self.pos,
                message: "invalid literal".to_owned(),
            })
        }
    }

    fn parse_object(&mut self) -> Result<JsonValue, GalaxyBrainError> {
        self.pos += 1; // '{'
        let mut map = BTreeMap::new();
        self.skip_ws();
        if self.bytes.get(self.pos) == Some(&b'}') {
            self.pos += 1;
            return Ok(JsonValue::Object(map));
        }
        loop {
            self.skip_ws();
            let key = self.parse_string()?;
            self.skip_ws();
            if self.bytes.get(self.pos) != Some(&b':') {
                return Err(GalaxyBrainError::InvalidJson {
                    offset: self.pos,
                    message: "expected `:` in JSON object".to_owned(),
                });
            }
            self.pos += 1;
            let val = self.parse_value()?;
            map.insert(key, val);
            self.skip_ws();
            match self.bytes.get(self.pos) {
                Some(&b',') => self.pos += 1,
                Some(&b'}') => {
                    self.pos += 1;
                    return Ok(JsonValue::Object(map));
                }
                _ => {
                    return Err(GalaxyBrainError::InvalidJson {
                        offset: self.pos,
                        message: "expected `,` or `}` in JSON object".to_owned(),
                    });
                }
            }
        }
    }

    fn parse_array(&mut self) -> Result<JsonValue, GalaxyBrainError> {
        self.pos += 1; // '['
        let mut items = Vec::new();
        self.skip_ws();
        if self.bytes.get(self.pos) == Some(&b']') {
            self.pos += 1;
            return Ok(JsonValue::Array(items));
        }
        loop {
            items.push(self.parse_value()?);
            self.skip_ws();
            match self.bytes.get(self.pos) {
                Some(&b',') => self.pos += 1,
                Some(&b']') => {
                    self.pos += 1;
                    return Ok(JsonValue::Array(items));
                }
                _ => {
                    return Err(GalaxyBrainError::InvalidJson {
                        offset: self.pos,
                        message: "expected `,` or `]` in JSON array".to_owned(),
                    });
                }
            }
        }
    }

    fn parse_string(&mut self) -> Result<String, GalaxyBrainError> {
        if self.bytes.get(self.pos) != Some(&b'"') {
            return Err(GalaxyBrainError::InvalidJson {
                offset: self.pos,
                message: "expected opening `\"` for string".to_owned(),
            });
        }
        self.pos += 1;
        let mut out = String::new();
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            if b == b'"' {
                self.pos += 1;
                return Ok(out);
            }
            if b == b'\\' {
                self.pos += 1;
                let Some(&esc) = self.bytes.get(self.pos) else {
                    return Err(GalaxyBrainError::InvalidJson {
                        offset: self.pos,
                        message: "unterminated escape sequence".to_owned(),
                    });
                };
                self.pos += 1;
                match esc {
                    b'"' => out.push('"'),
                    b'\\' => out.push('\\'),
                    b'/' => out.push('/'),
                    b'b' => out.push('\x08'),
                    b'f' => out.push('\x0c'),
                    b'n' => out.push('\n'),
                    b'r' => out.push('\r'),
                    b't' => out.push('\t'),
                    b'u' => {
                        let code = self.parse_hex4()?;
                        if (0xD800..=0xDBFF).contains(&code) {
                            if self.bytes.get(self.pos..self.pos + 2) != Some(b"\\u") {
                                return Err(GalaxyBrainError::InvalidJson {
                                    offset: self.pos,
                                    message: "missing low surrogate".to_owned(),
                                });
                            }
                            self.pos += 2;
                            let low = self.parse_hex4()?;
                            if !(0xDC00..=0xDFFF).contains(&low) {
                                return Err(GalaxyBrainError::InvalidJson {
                                    offset: self.pos,
                                    message: "invalid low surrogate".to_owned(),
                                });
                            }
                            let cp = 0x10000
                                + (((u32::from(code) - 0xD800) << 10) | (u32::from(low) - 0xDC00));
                            let ch = char::from_u32(cp).ok_or_else(|| {
                                GalaxyBrainError::InvalidJson {
                                    offset: self.pos,
                                    message: "invalid surrogate codepoint".to_owned(),
                                }
                            })?;
                            out.push(ch);
                        } else {
                            let ch = char::from_u32(u32::from(code)).ok_or_else(|| {
                                GalaxyBrainError::InvalidJson {
                                    offset: self.pos,
                                    message: "invalid \\uXXXX codepoint".to_owned(),
                                }
                            })?;
                            out.push(ch);
                        }
                    }
                    _ => {
                        return Err(GalaxyBrainError::InvalidJson {
                            offset: self.pos,
                            message: format!("unknown escape `\\{}`", esc as char),
                        });
                    }
                }
            } else {
                let rest = std::str::from_utf8(&self.bytes[self.pos..]).map_err(|_| {
                    GalaxyBrainError::InvalidJson {
                        offset: self.pos,
                        message: "invalid UTF-8 in JSON string".to_owned(),
                    }
                })?;
                let ch = rest
                    .chars()
                    .next()
                    .ok_or_else(|| GalaxyBrainError::InvalidJson {
                        offset: self.pos,
                        message: "unexpected EOF in string".to_owned(),
                    })?;
                out.push(ch);
                self.pos += ch.len_utf8();
            }
        }
        Err(GalaxyBrainError::InvalidJson {
            offset: self.pos,
            message: "unterminated JSON string".to_owned(),
        })
    }

    fn parse_hex4(&mut self) -> Result<u16, GalaxyBrainError> {
        let Some(slice) = self.bytes.get(self.pos..self.pos + 4) else {
            return Err(GalaxyBrainError::InvalidJson {
                offset: self.pos,
                message: "truncated \\uXXXX escape".to_owned(),
            });
        };
        let text = std::str::from_utf8(slice).map_err(|_| GalaxyBrainError::InvalidJson {
            offset: self.pos,
            message: "non-ASCII \\uXXXX escape".to_owned(),
        })?;
        self.pos += 4;
        u16::from_str_radix(text, 16).map_err(|_| GalaxyBrainError::InvalidJson {
            offset: self.pos - 4,
            message: "invalid hex in \\uXXXX escape".to_owned(),
        })
    }

    fn parse_number(&mut self) -> Result<JsonValue, GalaxyBrainError> {
        let start = self.pos;
        if self.bytes.get(self.pos) == Some(&b'-') {
            self.pos += 1;
        }
        let mut is_float = false;
        while let Some(&b) = self.bytes.get(self.pos) {
            match b {
                b'0'..=b'9' => self.pos += 1,
                b'.' | b'e' | b'E' => {
                    is_float = true;
                    self.pos += 1;
                    if matches!(b, b'e' | b'E')
                        && matches!(self.bytes.get(self.pos), Some(b'+' | b'-'))
                    {
                        self.pos += 1;
                    }
                }
                _ => break,
            }
        }
        let slice = std::str::from_utf8(&self.bytes[start..self.pos]).map_err(|_| {
            GalaxyBrainError::InvalidJson {
                offset: start,
                message: "invalid UTF-8 number".to_owned(),
            }
        })?;
        if is_float {
            let x: f64 = slice.parse().map_err(|_| GalaxyBrainError::InvalidJson {
                offset: start,
                message: format!("invalid float `{slice}`"),
            })?;
            if !x.is_finite() {
                return Err(GalaxyBrainError::non_finite(x));
            }
            Ok(JsonValue::Float(if x == 0.0 { 0.0 } else { x }))
        } else if slice.starts_with('-') {
            let n: i64 = slice.parse().map_err(|_| GalaxyBrainError::InvalidJson {
                offset: start,
                message: format!("invalid signed integer `{slice}`"),
            })?;
            Ok(JsonValue::Int(n))
        } else {
            let n: u64 = slice.parse().map_err(|_| GalaxyBrainError::InvalidJson {
                offset: start,
                message: format!("invalid unsigned integer `{slice}`"),
            })?;
            Ok(JsonValue::Uint(n))
        }
    }
}

fn take_string(
    map: &mut BTreeMap<String, JsonValue>,
    field: &'static str,
) -> Result<String, GalaxyBrainError> {
    match map.remove(field) {
        Some(JsonValue::String(s)) => Ok(s),
        None => Err(GalaxyBrainError::MissingRequiredField { field }),
        Some(_) => Err(GalaxyBrainError::InvalidJson {
            offset: 0,
            message: format!("expected string for field `{field}`"),
        }),
    }
}

fn take_string_array(
    map: &mut BTreeMap<String, JsonValue>,
    field: &'static str,
) -> Result<Vec<String>, GalaxyBrainError> {
    match map.remove(field) {
        Some(v) => json_value_to_string_array(v, field),
        None => Err(GalaxyBrainError::MissingRequiredField { field }),
    }
}

fn json_value_to_string_array(
    value: JsonValue,
    field: &'static str,
) -> Result<Vec<String>, GalaxyBrainError> {
    match value {
        JsonValue::Array(items) => {
            let mut out = Vec::with_capacity(items.len());
            for item in items {
                match item {
                    JsonValue::String(s) => out.push(s),
                    _ => {
                        return Err(GalaxyBrainError::InvalidJson {
                            offset: 0,
                            message: format!("expected string element in `{field}`"),
                        });
                    }
                }
            }
            Ok(out)
        }
        _ => Err(GalaxyBrainError::InvalidJson {
            offset: 0,
            message: format!("expected array for field `{field}`"),
        }),
    }
}

fn json_value_to_scalar(value: JsonValue) -> Result<GalaxyBrainValue, GalaxyBrainError> {
    match value {
        JsonValue::Bool(b) => Ok(GalaxyBrainValue::Bool(b)),
        JsonValue::Int(n) => Ok(GalaxyBrainValue::Int(n)),
        JsonValue::Uint(n) => Ok(GalaxyBrainValue::Uint(n)),
        JsonValue::Float(x) => GalaxyBrainValue::float(x),
        JsonValue::String(s) => Ok(GalaxyBrainValue::Text(s)),
        JsonValue::Array(_) | JsonValue::Object(_) => Err(GalaxyBrainError::InvalidJson {
            offset: 0,
            message: "`values` entries must be scalar JSON values".to_owned(),
        }),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::{Arc, Barrier};
    use std::thread;

    fn sample_input(kind: GalaxyBrainCardKind) -> GalaxyBrainCardInput {
        let mut values = BTreeMap::new();
        values.insert("alpha".to_owned(), GalaxyBrainValue::float(0.05).unwrap());
        values.insert("flag".to_owned(), GalaxyBrainValue::Bool(true));
        values.insert("neg_delta".to_owned(), GalaxyBrainValue::Int(-7));
        values.insert("samples".to_owned(), GalaxyBrainValue::Uint(128));
        values.insert(
            "tag".to_owned(),
            GalaxyBrainValue::Text(kind.as_str().to_owned()),
        );

        GalaxyBrainCardInput {
            id: format!("card-{}", kind.as_str()),
            title: format!("Sample {} card", kind.as_str()),
            card_kind: kind,
            equation: "D_max = h(α, β_1 ⊗ β_2) ≤ 150 ms".to_owned(),
            substituted: "D_max = h(0.05, 12.5 ⊗ 41.0) = 68.4 ms ≤ 150 ms".to_owned(),
            values,
            intuition: "Service envelope clears p95 SLO with 2.2x margin.".to_owned(),
            assumptions: vec![
                "stationary arrival burst <= 16 edits/s".to_owned(),
                "mmap base image resident".to_owned(),
            ],
            counterfactual:
                "If arrival burst exceeds 42 edits/s, Lyapunov gate sheds background branches."
                    .to_owned(),
            evidence_links: vec![
                "ci/VERIFICATION_MANIFEST.jsonl".to_owned(),
                "logs/run.ndjson#L12".to_owned(),
            ],
        }
    }

    #[test]
    fn all_ten_card_kinds_round_trip_deterministically() {
        assert_eq!(GalaxyBrainCardKind::ALL.len(), 10);
        for kind in GalaxyBrainCardKind::ALL {
            assert_eq!(GalaxyBrainCardKind::parse(kind.as_str()), Some(kind));
            let card = GalaxyBrainCard::new(sample_input(kind)).expect("valid card");
            let json1 = card.to_canonical_json();
            let parsed = GalaxyBrainCard::from_canonical_json(&json1).expect("round-trip parse");
            assert_eq!(parsed, card);
            assert_eq!(parsed.to_canonical_json(), json1);
            let human = card.render_human();
            assert!(human.contains(kind.as_str()));
            assert!(human.contains("equation:"));
            assert!(human.contains("substituted:"));
            assert!(human.contains("intuition:"));
            assert!(human.contains("assumptions:"));
            assert!(human.contains("counterfactual:"));
        }
    }

    #[test]
    fn multithreaded_1_8_32_reports_are_byte_identical() {
        let mut baseline: Option<String> = None;
        for &threads in &[1usize, 8, 32] {
            let barrier = Arc::new(Barrier::new(threads));
            let mut handles = Vec::with_capacity(threads);
            for tid in 0..threads {
                let b = Arc::clone(&barrier);
                handles.push(thread::spawn(move || {
                    b.wait();
                    let mut out = Vec::new();
                    for idx in 0..GalaxyBrainCardKind::ALL.len() {
                        if idx % threads == tid {
                            let kind = GalaxyBrainCardKind::ALL[idx];
                            let mut inp = sample_input(kind);
                            // Intentionally vary insertion/link ordering across threads.
                            if tid % 2 == 1 {
                                inp.evidence_links.reverse();
                            }
                            out.push(GalaxyBrainCard::new(inp).expect("valid card"));
                        }
                    }
                    out
                }));
            }
            let mut collector = GalaxyBrainCollector::new(GalaxyBrainConfig::enabled_default());
            // Collect in reverse thread order to perturb arrival schedule.
            for h in handles.into_iter().rev() {
                for card in h.join().expect("thread join") {
                    assert_eq!(collector.push(card), PushOutcome::Recorded);
                }
            }
            let report = collector.finish();
            assert_eq!(report.cards.len(), 10);
            assert_eq!(report.cards_truncated, 0);
            let json = report.to_canonical_json();
            let parsed = GalaxyBrainReport::from_canonical_json(&json).expect("report round-trip");
            assert_eq!(parsed, report);
            match &baseline {
                None => baseline = Some(json),
                Some(expected) => assert_eq!(
                    &json, expected,
                    "thread count {threads} diverged from 1-thread canonical report JSON"
                ),
            }
        }
    }

    #[test]
    fn negative_controls_reject_missing_mandatory_fields() {
        for field in [
            "id",
            "title",
            "equation",
            "substituted",
            "intuition",
            "assumptions",
            "counterfactual",
        ] {
            let mut inp = sample_input(GalaxyBrainCardKind::RobustRisk);
            match field {
                "id" => inp.id = "   ".to_owned(),
                "title" => inp.title = String::new(),
                "equation" => inp.equation = "\t\n ".to_owned(),
                "substituted" => inp.substituted = String::new(),
                "intuition" => inp.intuition = " ".to_owned(),
                "assumptions" => inp.assumptions.clear(),
                "counterfactual" => inp.counterfactual = String::new(),
                _ => unreachable!(),
            }
            assert_eq!(
                GalaxyBrainCard::new(inp),
                Err(GalaxyBrainError::MissingRequiredField { field }),
                "expected refusal for missing `{field}`"
            );
        }

        let mut blank_assumption = sample_input(GalaxyBrainCardKind::InfoBudget);
        blank_assumption.assumptions.push("   ".to_owned());
        assert_eq!(
            GalaxyBrainCard::new(blank_assumption),
            Err(GalaxyBrainError::EmptyAssumptionEntry { index: 2 })
        );

        assert!(GalaxyBrainValue::float(f64::NAN).is_err());
        assert!(GalaxyBrainValue::float(f64::INFINITY).is_err());
        assert!(GalaxyBrainValue::float(f64::NEG_INFINITY).is_err());

        // Malformed JSON missing counterfactual must also be rejected on decode.
        let bad_json = "{\"schema\":\"fln.galaxy-brain-card/1\",\"id\":\"x\",\"title\":\"t\",\"card_kind\":\"info_budget\",\"equation\":\"1=1\",\"substituted\":\"1=1\",\"intuition\":\"ok\",\"assumptions\":[\"a\"]}";
        assert_eq!(
            GalaxyBrainCard::from_canonical_json(bad_json),
            Err(GalaxyBrainError::MissingRequiredField {
                field: "counterfactual"
            })
        );
    }

    #[test]
    fn fl_inv_07_truncation_budget_and_zero_overhead_disabled_mode() {
        // Disabled mode must NEVER invoke push_lazy closure.
        let mut disabled = GalaxyBrainCollector::new(GalaxyBrainConfig::disabled());
        let outcome = disabled
            .push_lazy(|| -> Result<GalaxyBrainCard, GalaxyBrainError> {
                panic!("disabled collector must not evaluate lazy card builder");
            })
            .expect("disabled lazy push");
        assert_eq!(outcome, PushOutcome::Disabled);
        let disabled_report = disabled.finish();
        assert!(!disabled_report.enabled);
        assert!(disabled_report.cards.is_empty());
        assert_eq!(disabled_report.cards_truncated, 0);
        assert!(disabled_report.render_human().is_empty());

        // Card-count cap truncation (FL-INV-07).
        let mut capped = GalaxyBrainCollector::new(GalaxyBrainConfig {
            enabled: true,
            max_cards_per_run: 3,
            max_card_bytes: DEFAULT_MAX_CARD_BYTES,
        });
        for (i, kind) in GalaxyBrainCardKind::ALL.into_iter().enumerate() {
            let card = GalaxyBrainCard::new(sample_input(kind)).unwrap();
            let res = capped.push(card);
            if i < 3 {
                assert_eq!(res, PushOutcome::Recorded);
            } else {
                assert_eq!(res, PushOutcome::TruncatedCardCap);
            }
        }
        let report = capped.finish();
        assert_eq!(report.cards.len(), 3);
        assert_eq!(report.cards_truncated, 7);

        // Per-card byte cap truncation (FL-INV-07).
        let mut tiny_bytes = GalaxyBrainCollector::new(GalaxyBrainConfig {
            enabled: true,
            max_cards_per_run: 10,
            max_card_bytes: 32,
        });
        let card = GalaxyBrainCard::new(sample_input(GalaxyBrainCardKind::RewriteCert)).unwrap();
        assert_eq!(tiny_bytes.push(card), PushOutcome::TruncatedByteBudget);
        let report2 = tiny_bytes.finish();
        assert!(report2.cards.is_empty());
        assert_eq!(report2.cards_truncated, 1);
    }

    #[test]
    fn escaping_and_unicode_round_trip() {
        let mut inp = sample_input(GalaxyBrainCardKind::CausalEffect);
        inp.intuition = "Quote \"here\", slash \\, newline\nand tab\twith ∀x, x ≤ x.".to_owned();
        let card = GalaxyBrainCard::new(inp).unwrap();
        let json = card.to_canonical_json();
        assert!(!json.contains('\n'));
        let parsed = GalaxyBrainCard::from_canonical_json(&json).unwrap();
        assert_eq!(parsed, card);
    }
}
