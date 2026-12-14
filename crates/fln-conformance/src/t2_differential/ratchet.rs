//! Baseline identity binding, strict ratchet-ledger parsing, checkpoint-resume
//! identity validation, and deliberate epoch migration for file-scale T2/T3
//! differential verification (beads `fln-t2-baseline-identity-z90j` and
//! `fln-t2-baseline-identity-test-q7nm`).
#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::fs;
use std::path::{Path, PathBuf};

use super::{
    CheckpointJournal, LEDGER_SCHEMA, LEGACY_LEDGER_SCHEMA_V1, ObservedFileRow, SideVerdict,
    T2NormalizerId, TierStatus, fixture_digest_hex,
};

/// Resolved execution identity that a T2 ratchet verification run must bind to
/// its baseline ledger and every fresh or resumed per-file observation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct T2RunIdentity {
    pub pin_tag: String,
    pub pin_commit: String,
    pub normalizer: T2NormalizerId,
    pub population_digest: String,
}

impl T2RunIdentity {
    pub fn new(
        pin_tag: impl Into<String>,
        pin_commit: impl Into<String>,
        normalizer: T2NormalizerId,
        population_digest: impl Into<String>,
    ) -> Self {
        Self {
            pin_tag: pin_tag.into(),
            pin_commit: pin_commit.into(),
            normalizer,
            population_digest: population_digest.into(),
        }
    }
}

/// Concrete executable identity separating supplied path spelling from canonical
/// resolved path and real executable content bytes.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct T2ExecutableIdentity {
    pub supplied_path: PathBuf,
    pub resolved_path: PathBuf,
    pub content_digest: String,
}

impl T2ExecutableIdentity {
    pub fn inspect(path: &Path) -> Result<Self, String> {
        let resolved_path = fs::canonicalize(path)
            .map_err(|error| format!("canonicalize {}: {error}", path.display()))?;
        let bytes = fs::read(&resolved_path)
            .map_err(|error| format!("read {}: {error}", resolved_path.display()))?;
        Ok(Self {
            supplied_path: path.to_path_buf(),
            resolved_path,
            content_digest: fixture_digest_hex(&bytes),
        })
    }

    pub fn same_executable(&self, other: &Self) -> bool {
        self.resolved_path == other.resolved_path && self.content_digest == other.content_digest
    }
}

/// Deterministic content digest binding the canonical sorted population
/// `(file -> (family, source_digest))`.
pub fn compute_population_digest<'a>(
    entries: impl IntoIterator<Item = (&'a str, &'a str, &'a str)>,
) -> String {
    let mut canonical: BTreeMap<&str, (&str, &str)> = BTreeMap::new();
    for (file, family, source_digest) in entries {
        canonical.insert(file, (family, source_digest));
    }
    let mut encoded = String::new();
    for (file, (family, source_digest)) in canonical {
        encoded.push_str(family);
        encoded.push('\t');
        encoded.push_str(file);
        encoded.push('\t');
        encoded.push_str(source_digest);
        encoded.push('\n');
    }
    fixture_digest_hex(encoded.as_bytes())
}

/// Typed parse failure for a T2 ratchet ledger.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LedgerParseError {
    MissingHeader {
        header: &'static str,
    },
    DuplicateHeader {
        header: &'static str,
        line: usize,
    },
    EmptyHeader {
        header: &'static str,
        line: usize,
    },
    UnsupportedSchema {
        found: String,
        expected: &'static str,
        line: usize,
    },
    MalformedFloor {
        line: usize,
        detail: String,
    },
    DuplicateFloor {
        family: String,
        line: usize,
    },
    ZeroFloor {
        family: String,
        line: usize,
    },
    MissingFloors,
    MalformedRow {
        line: usize,
        detail: String,
    },
    DuplicateRow {
        file: String,
        line: usize,
    },
    PopulationDigestMismatch {
        declared: String,
        computed: String,
    },
}

impl LedgerParseError {
    pub const fn code(&self) -> &'static str {
        match self {
            Self::MissingHeader { .. } => "LEDGER_MISSING_HEADER",
            Self::DuplicateHeader { .. } => "LEDGER_DUPLICATE_HEADER",
            Self::EmptyHeader { .. } => "LEDGER_EMPTY_HEADER",
            Self::UnsupportedSchema { .. } => "LEDGER_UNSUPPORTED_SCHEMA",
            Self::MalformedFloor { .. } => "LEDGER_MALFORMED_FLOOR",
            Self::DuplicateFloor { .. } => "LEDGER_DUPLICATE_FLOOR",
            Self::ZeroFloor { .. } => "LEDGER_ZERO_FLOOR",
            Self::MissingFloors => "LEDGER_MISSING_FLOORS",
            Self::MalformedRow { .. } => "LEDGER_MALFORMED_ROW",
            Self::DuplicateRow { .. } => "LEDGER_DUPLICATE_ROW",
            Self::PopulationDigestMismatch { .. } => "LEDGER_POPULATION_DIGEST_MISMATCH",
        }
    }
}

impl fmt::Display for LedgerParseError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::MissingHeader { header } => {
                write!(
                    f,
                    "[{}] ledger missing required #{header}= header",
                    self.code()
                )
            }
            Self::DuplicateHeader { header, line } => {
                write!(
                    f,
                    "[{}] ledger:{line}: duplicate #{header}= header",
                    self.code()
                )
            }
            Self::EmptyHeader { header, line } => {
                write!(
                    f,
                    "[{}] ledger:{line}: empty #{header}= header",
                    self.code()
                )
            }
            Self::UnsupportedSchema {
                found,
                expected,
                line,
            } => write!(
                f,
                "[{}] ledger:{line}: unsupported schema {:?} (expected {:?})",
                self.code(),
                found,
                expected
            ),
            Self::MalformedFloor { line, detail } => {
                write!(f, "[{}] ledger:{line}: {detail}", self.code())
            }
            Self::DuplicateFloor { family, line } => {
                write!(
                    f,
                    "[{}] ledger:{line}: duplicate floor for family {family}",
                    self.code()
                )
            }
            Self::ZeroFloor { family, line } => {
                write!(
                    f,
                    "[{}] ledger:{line}: family floor for {family} must be nonzero",
                    self.code()
                )
            }
            Self::MissingFloors => {
                write!(
                    f,
                    "[{}] ledger must declare nonzero family floors",
                    self.code()
                )
            }
            Self::MalformedRow { line, detail } => {
                write!(f, "[{}] ledger:{line}: {detail}", self.code())
            }
            Self::DuplicateRow { file, line } => {
                write!(
                    f,
                    "[{}] ledger:{line}: duplicate row for {file}",
                    self.code()
                )
            }
            Self::PopulationDigestMismatch { declared, computed } => write!(
                f,
                "[{}] ledger population_digest mismatch: declared={declared} computed={computed}",
                self.code()
            ),
        }
    }
}

impl std::error::Error for LedgerParseError {}

/// Distinct classification for every identity and semantic ratchet problem.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum RatchetProblemKind {
    LedgerPinTagMismatch,
    LedgerPinCommitMismatch,
    LedgerNormalizerMismatch,
    LedgerPopulationDigestMismatch,
    RowPinTagMismatch,
    RowPinCommitMismatch,
    RowNormalizerMismatch,
    RowSourceDigestMismatch,
    DuplicateObservedFile,
    FalseAccept,
    Inconclusive,
    UnrecordedFile,
    FamilyDrift,
    PinVerdictDrift,
    AcceptanceRegression,
    PrimaryT2Regression,
    FullT2Regression,
    UnownedResidual,
    MissingObservedFile,
    FamilyFloorViolation,
}

impl RatchetProblemKind {
    pub const fn code(self) -> &'static str {
        match self {
            Self::LedgerPinTagMismatch => "RATCHET_LEDGER_PIN_TAG_MISMATCH",
            Self::LedgerPinCommitMismatch => "RATCHET_LEDGER_PIN_COMMIT_MISMATCH",
            Self::LedgerNormalizerMismatch => "RATCHET_LEDGER_NORMALIZER_MISMATCH",
            Self::LedgerPopulationDigestMismatch => "RATCHET_LEDGER_POPULATION_DIGEST_MISMATCH",
            Self::RowPinTagMismatch => "RATCHET_ROW_PIN_TAG_MISMATCH",
            Self::RowPinCommitMismatch => "RATCHET_ROW_PIN_COMMIT_MISMATCH",
            Self::RowNormalizerMismatch => "RATCHET_ROW_NORMALIZER_MISMATCH",
            Self::RowSourceDigestMismatch => "RATCHET_ROW_SOURCE_DIGEST_MISMATCH",
            Self::DuplicateObservedFile => "RATCHET_DUPLICATE_OBSERVED_FILE",
            Self::FalseAccept => "RATCHET_FALSE_ACCEPT",
            Self::Inconclusive => "RATCHET_INCONCLUSIVE",
            Self::UnrecordedFile => "RATCHET_UNRECORDED_FILE",
            Self::FamilyDrift => "RATCHET_FAMILY_DRIFT",
            Self::PinVerdictDrift => "RATCHET_PIN_VERDICT_DRIFT",
            Self::AcceptanceRegression => "RATCHET_ACCEPTANCE_REGRESSION",
            Self::PrimaryT2Regression => "RATCHET_PRIMARY_T2_REGRESSION",
            Self::FullT2Regression => "RATCHET_FULL_T2_REGRESSION",
            Self::UnownedResidual => "RATCHET_UNOWNED_RESIDUAL",
            Self::MissingObservedFile => "RATCHET_MISSING_OBSERVED_FILE",
            Self::FamilyFloorViolation => "RATCHET_FAMILY_FLOOR_VIOLATION",
        }
    }

    pub const fn is_identity(self) -> bool {
        matches!(
            self,
            Self::LedgerPinTagMismatch
                | Self::LedgerPinCommitMismatch
                | Self::LedgerNormalizerMismatch
                | Self::LedgerPopulationDigestMismatch
                | Self::RowPinTagMismatch
                | Self::RowPinCommitMismatch
                | Self::RowNormalizerMismatch
                | Self::RowSourceDigestMismatch
        )
    }
}

/// Structured diagnostic for one ratchet failure, retaining both expected and
/// observed identities whenever applicable.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RatchetProblem {
    pub kind: RatchetProblemKind,
    pub file: Option<String>,
    pub expected: Option<String>,
    pub observed: Option<String>,
    pub message: String,
}

impl RatchetProblem {
    fn new(
        kind: RatchetProblemKind,
        file: Option<String>,
        expected: Option<String>,
        observed: Option<String>,
        detail: String,
    ) -> Self {
        let message = format!("[{}] {detail}", kind.code());
        Self {
            kind,
            file,
            expected,
            observed,
            message,
        }
    }
}

/// One row of the checked-in T2 ratchet ledger.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct T2LedgerRow {
    pub family: String,
    pub file: String,
    /// Domain-separated digest of the source file bytes (`fln.t2-differential-ledger/2`).
    /// Empty only when decoded from a legacy v1 baseline during deliberate migration.
    pub source_digest: String,
    pub pin_verdict: SideVerdict,
    pub native_verdict: SideVerdict,
    pub primary_t2: TierStatus,
    pub full_t2: TierStatus,
    pub t3: TierStatus,
    pub diff_class: String,
    pub owner_or_note: String,
}

/// Checked-in T2 ratchet ledger with explicit epoch/commit/normalizer/population
/// identity headers and per-family nonzero floors.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct T2RatchetLedger {
    pub schema: String,
    pub pin_tag: String,
    pub pin_commit: String,
    pub normalizer_id: String,
    pub population_digest: String,
    pub family_floors: BTreeMap<String, usize>,
    pub rows: BTreeMap<String, T2LedgerRow>,
}

/// Result of verifying live observations or preflight identity against a [`T2RatchetLedger`].
#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct RatchetVerdict {
    pub structured_problems: Vec<RatchetProblem>,
    pub problems: Vec<String>,
    pub improvements: Vec<String>,
}

impl RatchetVerdict {
    pub fn is_clean(&self) -> bool {
        self.structured_problems.is_empty()
    }

    pub fn has_kind(&self, kind: RatchetProblemKind) -> bool {
        self.structured_problems.iter().any(|p| p.kind == kind)
    }

    pub fn has_identity_problem(&self) -> bool {
        self.structured_problems
            .iter()
            .any(|p| p.kind.is_identity())
    }

    pub fn earliest_kind(&self) -> Option<RatchetProblemKind> {
        self.structured_problems.first().map(|p| p.kind)
    }

    fn push_problem(&mut self, problem: RatchetProblem) {
        self.problems.push(problem.message.clone());
        self.structured_problems.push(problem);
    }
}

impl T2RatchetLedger {
    /// Construct a canonical v2 ratchet ledger, computing `population_digest`
    /// deterministically from `rows`.
    pub fn new(
        pin_tag: impl Into<String>,
        pin_commit: impl Into<String>,
        normalizer: T2NormalizerId,
        family_floors: BTreeMap<String, usize>,
        rows: BTreeMap<String, T2LedgerRow>,
    ) -> Self {
        let population_digest = compute_population_digest(
            rows.values()
                .map(|r| (r.file.as_str(), r.family.as_str(), r.source_digest.as_str())),
        );
        Self {
            schema: LEDGER_SCHEMA.to_owned(),
            pin_tag: pin_tag.into(),
            pin_commit: pin_commit.into(),
            normalizer_id: normalizer.as_str().to_owned(),
            population_digest,
            family_floors,
            rows,
        }
    }

    /// Strict parser for ordinary verification (`fln.t2-differential-ledger/2`).
    /// Refuses missing/duplicate/empty headers, unsupported schema (including legacy v1),
    /// duplicate/zero floors, malformed/duplicate rows, and inconsistent population digest.
    pub fn parse(text: &str) -> Result<Self, LedgerParseError> {
        Self::parse_inner(text, false)
    }

    /// Parser used exclusively by the deliberate epoch-migration command:
    /// accepts either current v2 or legacy v1 baselines while still enforcing
    /// header uniqueness, required identity fields, and nonzero floors.
    pub fn parse_for_migration(text: &str) -> Result<Self, LedgerParseError> {
        Self::parse_inner(text, true)
    }

    fn parse_inner(text: &str, allow_legacy_v1: bool) -> Result<Self, LedgerParseError> {
        let mut schema: Option<(String, usize)> = None;
        let mut pin_tag: Option<String> = None;
        let mut pin_commit: Option<String> = None;
        let mut normalizer_id: Option<String> = None;
        let mut population_digest: Option<String> = None;
        let mut family_floors = BTreeMap::new();
        let mut raw_rows: Vec<(usize, &str)> = Vec::new();
        let mut rows = BTreeMap::new();

        for (index, line) in text.lines().enumerate() {
            let line_no = index + 1;
            let trimmed = line.trim();
            if trimmed.is_empty() {
                continue;
            }
            if let Some(rest) = trimmed.strip_prefix('#') {
                let rest = rest.trim();
                if let Some(val) = rest.strip_prefix("schema=") {
                    if schema.is_some() {
                        return Err(LedgerParseError::DuplicateHeader {
                            header: "schema",
                            line: line_no,
                        });
                    }
                    let val = val.trim();
                    if val.is_empty() {
                        return Err(LedgerParseError::EmptyHeader {
                            header: "schema",
                            line: line_no,
                        });
                    }
                    schema = Some((val.to_owned(), line_no));
                } else if let Some(val) = rest.strip_prefix("pin_tag=") {
                    if pin_tag.is_some() {
                        return Err(LedgerParseError::DuplicateHeader {
                            header: "pin_tag",
                            line: line_no,
                        });
                    }
                    let val = val.trim();
                    if val.is_empty() {
                        return Err(LedgerParseError::EmptyHeader {
                            header: "pin_tag",
                            line: line_no,
                        });
                    }
                    pin_tag = Some(val.to_owned());
                } else if let Some(val) = rest.strip_prefix("pin_commit=") {
                    if pin_commit.is_some() {
                        return Err(LedgerParseError::DuplicateHeader {
                            header: "pin_commit",
                            line: line_no,
                        });
                    }
                    let val = val.trim();
                    if val.is_empty() {
                        return Err(LedgerParseError::EmptyHeader {
                            header: "pin_commit",
                            line: line_no,
                        });
                    }
                    pin_commit = Some(val.to_owned());
                } else if let Some(val) = rest.strip_prefix("normalizer=") {
                    if normalizer_id.is_some() {
                        return Err(LedgerParseError::DuplicateHeader {
                            header: "normalizer",
                            line: line_no,
                        });
                    }
                    let val = val.trim();
                    if val.is_empty() {
                        return Err(LedgerParseError::EmptyHeader {
                            header: "normalizer",
                            line: line_no,
                        });
                    }
                    normalizer_id = Some(val.to_owned());
                } else if let Some(val) = rest.strip_prefix("population_digest=") {
                    if population_digest.is_some() {
                        return Err(LedgerParseError::DuplicateHeader {
                            header: "population_digest",
                            line: line_no,
                        });
                    }
                    let val = val.trim();
                    if val.is_empty() {
                        return Err(LedgerParseError::EmptyHeader {
                            header: "population_digest",
                            line: line_no,
                        });
                    }
                    population_digest = Some(val.to_owned());
                } else if let Some(val) = rest.strip_prefix("floor ") {
                    let parts: Vec<&str> = val.split_whitespace().collect();
                    if parts.len() != 2 {
                        return Err(LedgerParseError::MalformedFloor {
                            line: line_no,
                            detail: "malformed floor directive".to_owned(),
                        });
                    }
                    let floor = parts[1].parse::<usize>().map_err(|_| {
                        LedgerParseError::MalformedFloor {
                            line: line_no,
                            detail: format!("invalid floor count {:?}", parts[1]),
                        }
                    })?;
                    if floor == 0 {
                        return Err(LedgerParseError::ZeroFloor {
                            family: parts[0].to_owned(),
                            line: line_no,
                        });
                    }
                    if family_floors.insert(parts[0].to_owned(), floor).is_some() {
                        return Err(LedgerParseError::DuplicateFloor {
                            family: parts[0].to_owned(),
                            line: line_no,
                        });
                    }
                }
                continue;
            }
            raw_rows.push((line_no, line));
        }

        let (schema_value, schema_line) =
            schema.ok_or(LedgerParseError::MissingHeader { header: "schema" })?;
        let is_legacy = if schema_value == LEDGER_SCHEMA {
            false
        } else if allow_legacy_v1 && schema_value == LEGACY_LEDGER_SCHEMA_V1 {
            true
        } else {
            return Err(LedgerParseError::UnsupportedSchema {
                found: schema_value,
                expected: LEDGER_SCHEMA,
                line: schema_line,
            });
        };

        let pin_tag = pin_tag.ok_or(LedgerParseError::MissingHeader { header: "pin_tag" })?;
        let normalizer_id = normalizer_id.ok_or(LedgerParseError::MissingHeader {
            header: "normalizer",
        })?;
        let pin_commit = if is_legacy {
            pin_commit.unwrap_or_else(|| "legacy-v1-unspecified".to_owned())
        } else {
            pin_commit.ok_or(LedgerParseError::MissingHeader {
                header: "pin_commit",
            })?
        };
        let declared_population_digest = if is_legacy {
            population_digest.unwrap_or_default()
        } else {
            population_digest.ok_or(LedgerParseError::MissingHeader {
                header: "population_digest",
            })?
        };
        if family_floors.is_empty() {
            return Err(LedgerParseError::MissingFloors);
        }

        for (line_no, line) in raw_rows {
            let fields: Vec<&str> = line.split('\t').collect();
            let row = if is_legacy {
                if fields.len() != 9 {
                    return Err(LedgerParseError::MalformedRow {
                        line: line_no,
                        detail: format!(
                            "expected 9 tab-separated fields for legacy v1 ledger, found {}",
                            fields.len()
                        ),
                    });
                }
                Self::parse_row_fields(line_no, fields[0], fields[1], "", &fields[2..])?
            } else {
                if fields.len() != 10 {
                    return Err(LedgerParseError::MalformedRow {
                        line: line_no,
                        detail: format!(
                            "expected 10 tab-separated fields for v2 ledger, found {}",
                            fields.len()
                        ),
                    });
                }
                if fields[2].trim().is_empty() {
                    return Err(LedgerParseError::MalformedRow {
                        line: line_no,
                        detail: format!("empty source_digest for {}", fields[1]),
                    });
                }
                Self::parse_row_fields(line_no, fields[0], fields[1], fields[2], &fields[3..])?
            };
            if rows.insert(row.file.clone(), row).is_some() {
                return Err(LedgerParseError::DuplicateRow {
                    file: fields[1].to_owned(),
                    line: line_no,
                });
            }
        }

        let population_digest = if is_legacy {
            declared_population_digest
        } else {
            let computed = compute_population_digest(
                rows.values()
                    .map(|r| (r.file.as_str(), r.family.as_str(), r.source_digest.as_str())),
            );
            if declared_population_digest != computed {
                return Err(LedgerParseError::PopulationDigestMismatch {
                    declared: declared_population_digest,
                    computed,
                });
            }
            declared_population_digest
        };
        Ok(Self {
            schema: schema_value,
            pin_tag,
            pin_commit,
            normalizer_id,
            population_digest,
            family_floors,
            rows,
        })
    }

    fn parse_row_fields(
        line_no: usize,
        family: &str,
        file: &str,
        source_digest: &str,
        rest: &[&str],
    ) -> Result<T2LedgerRow, LedgerParseError> {
        if family.trim().is_empty() {
            return Err(LedgerParseError::MalformedRow {
                line: line_no,
                detail: "empty family column".to_owned(),
            });
        }
        if file.trim().is_empty() {
            return Err(LedgerParseError::MalformedRow {
                line: line_no,
                detail: "empty file column".to_owned(),
            });
        }
        let pin_verdict =
            SideVerdict::parse(rest[0]).ok_or_else(|| LedgerParseError::MalformedRow {
                line: line_no,
                detail: format!("invalid pin_verdict {:?}", rest[0]),
            })?;
        let native_verdict =
            SideVerdict::parse(rest[1]).ok_or_else(|| LedgerParseError::MalformedRow {
                line: line_no,
                detail: format!("invalid native_verdict {:?}", rest[1]),
            })?;
        let primary_t2 =
            TierStatus::parse(rest[2]).ok_or_else(|| LedgerParseError::MalformedRow {
                line: line_no,
                detail: format!("invalid primary_t2 {:?}", rest[2]),
            })?;
        let full_t2 = TierStatus::parse(rest[3]).ok_or_else(|| LedgerParseError::MalformedRow {
            line: line_no,
            detail: format!("invalid full_t2 {:?}", rest[3]),
        })?;
        let t3 = TierStatus::parse(rest[4]).ok_or_else(|| LedgerParseError::MalformedRow {
            line: line_no,
            detail: format!("invalid t3 {:?}", rest[4]),
        })?;
        Ok(T2LedgerRow {
            family: family.to_owned(),
            file: file.to_owned(),
            source_digest: source_digest.to_owned(),
            pin_verdict,
            native_verdict,
            primary_t2,
            full_t2,
            t3,
            diff_class: rest[5].to_owned(),
            owner_or_note: rest[6].to_owned(),
        })
    }

    pub fn render(&self) -> String {
        let mut out = String::new();
        out.push_str(&format!("# schema={LEDGER_SCHEMA}\n"));
        out.push_str(&format!("# pin_tag={}\n", self.pin_tag));
        out.push_str(&format!("# pin_commit={}\n", self.pin_commit));
        out.push_str(&format!("# normalizer={}\n", self.normalizer_id));
        out.push_str(&format!("# population_digest={}\n", self.population_digest));
        for (family, floor) in &self.family_floors {
            out.push_str(&format!("# floor {family} {floor}\n"));
        }
        out.push_str("# family\tfile\tsource_digest\tpin_verdict\tnative_verdict\tprimary_t2\tfull_t2\tt3\tdiff_class\towner_or_note\n");
        for row in self.rows.values() {
            out.push_str(&format!(
                "{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\n",
                row.family,
                row.file,
                row.source_digest,
                row.pin_verdict.as_str(),
                row.native_verdict.as_str(),
                row.primary_t2.as_str(),
                row.full_t2.as_str(),
                row.t3.as_str(),
                row.diff_class,
                row.owner_or_note,
            ));
        }
        out
    }

    fn verify_header_identity(&self, run: &T2RunIdentity, verdict: &mut RatchetVerdict) {
        if self.pin_tag != run.pin_tag {
            verdict.push_problem(RatchetProblem::new(
                RatchetProblemKind::LedgerPinTagMismatch,
                None,
                Some(run.pin_tag.clone()),
                Some(self.pin_tag.clone()),
                format!(
                    "baseline ledger pin_tag mismatch: expected active run pin_tag={:?}, ledger declares pin_tag={:?}",
                    run.pin_tag, self.pin_tag
                ),
            ));
        }
        if self.pin_commit != run.pin_commit {
            verdict.push_problem(RatchetProblem::new(
                RatchetProblemKind::LedgerPinCommitMismatch,
                None,
                Some(run.pin_commit.clone()),
                Some(self.pin_commit.clone()),
                format!(
                    "baseline ledger pin_commit mismatch (pin_tag={:?}): expected active run pin_commit={:?}, ledger declares pin_commit={:?}",
                    run.pin_tag, run.pin_commit, self.pin_commit
                ),
            ));
        }
        if self.normalizer_id != run.normalizer.as_str() {
            verdict.push_problem(RatchetProblem::new(
                RatchetProblemKind::LedgerNormalizerMismatch,
                None,
                Some(run.normalizer.as_str().to_owned()),
                Some(self.normalizer_id.clone()),
                format!(
                    "baseline ledger normalizer mismatch: expected active run normalizer={:?}, ledger declares normalizer={:?}",
                    run.normalizer.as_str(),
                    self.normalizer_id
                ),
            ));
        }
        if self.population_digest != run.population_digest {
            verdict.push_problem(RatchetProblem::new(
                RatchetProblemKind::LedgerPopulationDigestMismatch,
                None,
                Some(run.population_digest.clone()),
                Some(self.population_digest.clone()),
                format!(
                    "baseline ledger population_digest mismatch: expected active population_digest={:?}, ledger declares population_digest={:?}",
                    run.population_digest, self.population_digest
                ),
            ));
        }
    }

    /// Pre-work identity check executed BEFORE running the pinned Reference or
    /// loading expensive Lean imports. Verifies epoch tag, commit, normalizer,
    /// canonical population digest, per-file source bytes, population bijection,
    /// and per-family floors, reporting both expected and observed identities.
    pub fn verify_preflight(
        &self,
        run: &T2RunIdentity,
        population: &BTreeMap<String, (String, String)>,
    ) -> RatchetVerdict {
        let mut verdict = RatchetVerdict::default();
        self.verify_header_identity(run, &mut verdict);

        let mut counts_by_family: BTreeMap<&str, usize> = BTreeMap::new();
        for (file, (family, source_digest)) in population {
            *counts_by_family.entry(family.as_str()).or_default() += 1;
            let Some(expected) = self.rows.get(file) else {
                verdict.push_problem(RatchetProblem::new(
                    RatchetProblemKind::UnrecordedFile,
                    Some(file.clone()),
                    None,
                    Some(family.clone()),
                    format!(
                        "unrecorded file {file} (family {family}); migrate ledger deliberately"
                    ),
                ));
                continue;
            };
            if expected.family != *family {
                verdict.push_problem(RatchetProblem::new(
                    RatchetProblemKind::FamilyDrift,
                    Some(file.clone()),
                    Some(expected.family.clone()),
                    Some(family.clone()),
                    format!("{file}: family drifted {} -> {family}", expected.family),
                ));
            }
            if expected.source_digest != *source_digest {
                verdict.push_problem(RatchetProblem::new(
                    RatchetProblemKind::RowSourceDigestMismatch,
                    Some(file.clone()),
                    Some(expected.source_digest.clone()),
                    Some(source_digest.clone()),
                    format!(
                        "{file}: source bytes changed since baseline (ledger source_digest={}, active source_digest={source_digest})",
                        expected.source_digest
                    ),
                ));
            }
        }

        for file in self.rows.keys() {
            if !population.contains_key(file) {
                verdict.push_problem(RatchetProblem::new(
                    RatchetProblemKind::MissingObservedFile,
                    Some(file.clone()),
                    Some(file.clone()),
                    None,
                    format!(
                        "missing population file for ledger row {file} (population cannot shrink silently)"
                    ),
                ));
            }
        }

        for (family, floor) in &self.family_floors {
            let count = counts_by_family.get(family.as_str()).copied().unwrap_or(0);
            if count < *floor {
                verdict.push_problem(RatchetProblem::new(
                    RatchetProblemKind::FamilyFloorViolation,
                    None,
                    Some(floor.to_string()),
                    Some(count.to_string()),
                    format!(
                        "family {family} has {count} files, below declared nonzero floor {floor}"
                    ),
                ));
            }
        }

        verdict
    }

    /// Enforce all T2 identity and semantic ratchet laws against live (or resumed)
    /// observed rows bound to `run`:
    /// 1. Ledger `pin_tag`, `pin_commit`, `normalizer_id`, and `population_digest` match `run`.
    /// 2. Every observed row's `pin_tag`, `pin_commit`, `normalizer`, and `source_digest` match
    ///    `run` and the baseline (catching mixed-epoch rows and changed sources).
    /// 3. Zero false accepts (`pin=reject, native=accept`) and zero inconclusives.
    /// 4. Zero T2 or acceptance regressions, mandatory residual ownership, exact bijection,
    ///    and nonzero per-family floors.
    pub fn verify(&self, run: &T2RunIdentity, observed: &[ObservedFileRow]) -> RatchetVerdict {
        let mut verdict = RatchetVerdict::default();
        self.verify_header_identity(run, &mut verdict);

        let mut counts_by_family: BTreeMap<&str, usize> = BTreeMap::new();
        let mut seen = BTreeSet::new();

        for row in observed {
            if !seen.insert(row.file.as_str()) {
                verdict.push_problem(RatchetProblem::new(
                    RatchetProblemKind::DuplicateObservedFile,
                    Some(row.file.clone()),
                    None,
                    Some(row.file.clone()),
                    format!("duplicate observed file {}", row.file),
                ));
                continue;
            }
            *counts_by_family.entry(row.family.as_str()).or_default() += 1;

            if row.pin_tag != run.pin_tag {
                verdict.push_problem(RatchetProblem::new(
                    RatchetProblemKind::RowPinTagMismatch,
                    Some(row.file.clone()),
                    Some(run.pin_tag.clone()),
                    Some(row.pin_tag.clone()),
                    format!(
                        "{}: observed row pin_tag mismatch: expected run pin_tag={:?}, observed row pin_tag={:?}",
                        row.file, run.pin_tag, row.pin_tag
                    ),
                ));
            }
            if row.pin_commit != run.pin_commit {
                verdict.push_problem(RatchetProblem::new(
                    RatchetProblemKind::RowPinCommitMismatch,
                    Some(row.file.clone()),
                    Some(run.pin_commit.clone()),
                    Some(row.pin_commit.clone()),
                    format!(
                        "{}: observed row pin_commit mismatch: expected run pin_commit={:?}, observed row pin_commit={:?}",
                        row.file, run.pin_commit, row.pin_commit
                    ),
                ));
            }
            if row.normalizer != run.normalizer.as_str() {
                verdict.push_problem(RatchetProblem::new(
                    RatchetProblemKind::RowNormalizerMismatch,
                    Some(row.file.clone()),
                    Some(run.normalizer.as_str().to_owned()),
                    Some(row.normalizer.clone()),
                    format!(
                        "{}: observed row normalizer mismatch: expected run normalizer={:?}, observed row normalizer={:?}",
                        row.file,
                        run.normalizer.as_str(),
                        row.normalizer
                    ),
                ));
            }

            // Constitutional compatibility law: never falsely accept what the Reference rejects.
            if row.pin_verdict == SideVerdict::Reject && row.native_verdict == SideVerdict::Accept {
                verdict.push_problem(RatchetProblem::new(
                    RatchetProblemKind::FalseAccept,
                    Some(row.file.clone()),
                    Some("reject".to_owned()),
                    Some("accept".to_owned()),
                    format!(
                        "FALSE ACCEPT: {} rejected by pinned Reference but accepted by FrankenLean",
                        row.file
                    ),
                ));
            }
            if row.pin_verdict == SideVerdict::Inconclusive
                || row.native_verdict == SideVerdict::Inconclusive
            {
                verdict.push_problem(RatchetProblem::new(
                    RatchetProblemKind::Inconclusive,
                    Some(row.file.clone()),
                    Some("accept|reject".to_owned()),
                    Some(format!(
                        "pin={},native={}",
                        row.pin_verdict.as_str(),
                        row.native_verdict.as_str()
                    )),
                    format!(
                        "INCONCLUSIVE: {} pin={} native={} ({})",
                        row.file,
                        row.pin_verdict.as_str(),
                        row.native_verdict.as_str(),
                        row.first_difference
                    ),
                ));
                continue;
            }

            let Some(expected) = self.rows.get(&row.file) else {
                verdict.push_problem(RatchetProblem::new(
                    RatchetProblemKind::UnrecordedFile,
                    Some(row.file.clone()),
                    None,
                    Some(row.family.clone()),
                    format!(
                        "unrecorded file {} (family {}); migrate ledger deliberately",
                        row.file, row.family
                    ),
                ));
                continue;
            };
            if expected.source_digest != row.source_digest {
                verdict.push_problem(RatchetProblem::new(
                    RatchetProblemKind::RowSourceDigestMismatch,
                    Some(row.file.clone()),
                    Some(expected.source_digest.clone()),
                    Some(row.source_digest.clone()),
                    format!(
                        "{}: source_digest mismatch: expected ledger source_digest={:?}, observed row source_digest={:?}",
                        row.file, expected.source_digest, row.source_digest
                    ),
                ));
            }
            if expected.family != row.family {
                verdict.push_problem(RatchetProblem::new(
                    RatchetProblemKind::FamilyDrift,
                    Some(row.file.clone()),
                    Some(expected.family.clone()),
                    Some(row.family.clone()),
                    format!(
                        "{}: family drifted {} -> {}",
                        row.file, expected.family, row.family
                    ),
                ));
            }
            if expected.pin_verdict != row.pin_verdict {
                verdict.push_problem(RatchetProblem::new(
                    RatchetProblemKind::PinVerdictDrift,
                    Some(row.file.clone()),
                    Some(expected.pin_verdict.as_str().to_owned()),
                    Some(row.pin_verdict.as_str().to_owned()),
                    format!(
                        "{}: pinned Reference verdict drifted {} -> {}",
                        row.file,
                        expected.pin_verdict.as_str(),
                        row.pin_verdict.as_str()
                    ),
                ));
            }
            if expected.native_verdict == SideVerdict::Accept
                && row.native_verdict != SideVerdict::Accept
            {
                verdict.push_problem(RatchetProblem::new(
                    RatchetProblemKind::AcceptanceRegression,
                    Some(row.file.clone()),
                    Some("accept".to_owned()),
                    Some(row.native_verdict.as_str().to_owned()),
                    format!(
                        "REGRESSION (acceptance): {} was accept, now {}",
                        row.file,
                        row.native_verdict.as_str()
                    ),
                ));
            }
            if expected.primary_t2 == TierStatus::Identical
                && row.primary_t2 != TierStatus::Identical
            {
                verdict.push_problem(RatchetProblem::new(
                    RatchetProblemKind::PrimaryT2Regression,
                    Some(row.file.clone()),
                    Some("identical".to_owned()),
                    Some(row.primary_t2.as_str().to_owned()),
                    format!(
                        "REGRESSION (primary T2): {} was identical, now {} ({})",
                        row.file,
                        row.primary_t2.as_str(),
                        row.first_difference
                    ),
                ));
            }
            if expected.full_t2 == TierStatus::Identical && row.full_t2 != TierStatus::Identical {
                verdict.push_problem(RatchetProblem::new(
                    RatchetProblemKind::FullT2Regression,
                    Some(row.file.clone()),
                    Some("identical".to_owned()),
                    Some(row.full_t2.as_str().to_owned()),
                    format!(
                        "REGRESSION (full T2): {} was identical, now {} ({})",
                        row.file,
                        row.full_t2.as_str(),
                        row.first_difference
                    ),
                ));
            }

            if row.full_t2 != TierStatus::Identical
                && row.pin_verdict == SideVerdict::Accept
                && (expected.diff_class.trim().is_empty()
                    || expected.owner_or_note.trim().is_empty())
            {
                verdict.push_problem(RatchetProblem::new(
                    RatchetProblemKind::UnownedResidual,
                    Some(row.file.clone()),
                    Some("non-empty diff_class and owner_or_note".to_owned()),
                    Some(format!(
                        "diff_class={:?},owner_or_note={:?}",
                        expected.diff_class, expected.owner_or_note
                    )),
                    format!(
                        "UNOWNED RESIDUAL: {} has non-identical status without diff_class and owner_or_note",
                        row.file
                    ),
                ));
            }

            if expected.full_t2 != TierStatus::Identical && row.full_t2 == TierStatus::Identical {
                verdict
                    .improvements
                    .push(format!("IMPROVED (full T2): {}", row.file));
            } else if expected.primary_t2 != TierStatus::Identical
                && row.primary_t2 == TierStatus::Identical
            {
                verdict
                    .improvements
                    .push(format!("IMPROVED (primary T2): {}", row.file));
            } else if expected.native_verdict != SideVerdict::Accept
                && row.native_verdict == SideVerdict::Accept
                && row.pin_verdict == SideVerdict::Accept
            {
                verdict
                    .improvements
                    .push(format!("IMPROVED (accepted): {}", row.file));
            }
        }

        for file in self.rows.keys() {
            if !seen.contains(file.as_str()) {
                verdict.push_problem(RatchetProblem::new(
                    RatchetProblemKind::MissingObservedFile,
                    Some(file.clone()),
                    Some(file.clone()),
                    None,
                    format!(
                        "missing observed file for ledger row {file} (population cannot shrink silently)"
                    ),
                ));
            }
        }

        for (family, floor) in &self.family_floors {
            let count = counts_by_family.get(family.as_str()).copied().unwrap_or(0);
            if count < *floor {
                verdict.push_problem(RatchetProblem::new(
                    RatchetProblemKind::FamilyFloorViolation,
                    None,
                    Some(floor.to_string()),
                    Some(count.to_string()),
                    format!(
                        "family {family} observed {count} files, below declared nonzero floor {floor}"
                    ),
                ));
            }
        }

        verdict
    }
}

/// Typed classification for checkpoint resume validation failures.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum CheckpointProblemKind {
    PartialOrCorruptedRecord,
    MixedEpochPinTag,
    MixedEpochPinCommit,
    MixedEpochNormalizer,
    ChangedSourceDigest,
}

impl CheckpointProblemKind {
    pub const fn code(self) -> &'static str {
        match self {
            Self::PartialOrCorruptedRecord => "CHECKPOINT_PARTIAL_RECORD",
            Self::MixedEpochPinTag => "CHECKPOINT_MIXED_EPOCH_PIN_TAG",
            Self::MixedEpochPinCommit => "CHECKPOINT_MIXED_EPOCH_PIN_COMMIT",
            Self::MixedEpochNormalizer => "CHECKPOINT_MIXED_EPOCH_NORMALIZER",
            Self::ChangedSourceDigest => "CHECKPOINT_CHANGED_SOURCE_DIGEST",
        }
    }
}

/// Structured failure reported when validating a resume checkpoint against an active run.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CheckpointProblem {
    pub kind: CheckpointProblemKind,
    pub file: Option<String>,
    pub expected: Option<String>,
    pub observed: Option<String>,
    pub message: String,
}

impl CheckpointProblem {
    fn new(
        kind: CheckpointProblemKind,
        file: Option<String>,
        expected: Option<String>,
        observed: Option<String>,
        detail: String,
    ) -> Self {
        let message = format!("[{}] {detail}", kind.code());
        Self {
            kind,
            file,
            expected,
            observed,
            message,
        }
    }
}

impl CheckpointJournal {
    /// Validate every recorded row in this checkpoint against the active run
    /// identity and source population before reusing cached rows.
    ///
    /// When `allow_partial_tail` is `false`, any truncated or malformed JSONL
    /// record yields `CheckpointProblemKind::PartialOrCorruptedRecord` so
    /// incomplete runs never pass silently.
    pub fn validate_for_resume(
        &self,
        run: &T2RunIdentity,
        population: &BTreeMap<String, (String, String)>,
        allow_partial_tail: bool,
    ) -> Vec<CheckpointProblem> {
        let mut problems = Vec::new();
        if !allow_partial_tail && self.corrupted_lines() > 0 {
            problems.push(CheckpointProblem::new(
                CheckpointProblemKind::PartialOrCorruptedRecord,
                None,
                Some("0 corrupted/partial lines".to_owned()),
                Some(format!("{} corrupted/partial line(s)", self.corrupted_lines())),
                format!(
                    "checkpoint {} contains {} partial or corrupted JSONL record(s); pass explicit partial-resume recovery or start a clean run",
                    self.path().display(),
                    self.corrupted_lines()
                ),
            ));
        }
        for row in self.entries().values() {
            if row.pin_tag != run.pin_tag {
                problems.push(CheckpointProblem::new(
                    CheckpointProblemKind::MixedEpochPinTag,
                    Some(row.file.clone()),
                    Some(run.pin_tag.clone()),
                    Some(row.pin_tag.clone()),
                    format!(
                        "{}: mixed-epoch checkpoint pin_tag: expected active run pin_tag={:?}, checkpoint row has pin_tag={:?}",
                        row.file, run.pin_tag, row.pin_tag
                    ),
                ));
            }
            if row.pin_commit != run.pin_commit {
                problems.push(CheckpointProblem::new(
                    CheckpointProblemKind::MixedEpochPinCommit,
                    Some(row.file.clone()),
                    Some(run.pin_commit.clone()),
                    Some(row.pin_commit.clone()),
                    format!(
                        "{}: mixed-epoch checkpoint pin_commit: expected active run pin_commit={:?}, checkpoint row has pin_commit={:?}",
                        row.file, run.pin_commit, row.pin_commit
                    ),
                ));
            }
            if row.normalizer != run.normalizer.as_str() {
                problems.push(CheckpointProblem::new(
                    CheckpointProblemKind::MixedEpochNormalizer,
                    Some(row.file.clone()),
                    Some(run.normalizer.as_str().to_owned()),
                    Some(row.normalizer.clone()),
                    format!(
                        "{}: mixed-epoch checkpoint normalizer: expected active run normalizer={:?}, checkpoint row has normalizer={:?}",
                        row.file,
                        run.normalizer.as_str(),
                        row.normalizer
                    ),
                ));
            }
            if let Some((_, active_digest)) = population.get(&row.file)
                && row.source_digest != *active_digest
            {
                problems.push(CheckpointProblem::new(
                    CheckpointProblemKind::ChangedSourceDigest,
                    Some(row.file.clone()),
                    Some(active_digest.clone()),
                    Some(row.source_digest.clone()),
                    format!(
                        "{}: checkpoint source_digest stale: expected active source_digest={:?}, checkpoint row has source_digest={:?}",
                        row.file, active_digest, row.source_digest
                    ),
                ));
            }
        }
        problems
    }
}

/// One per-file transition recorded during deliberate epoch migration.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MigrationFileChange {
    pub file: String,
    pub family: String,
    pub old_value: String,
    pub new_value: String,
    pub first_difference: String,
    pub explanation: Option<String>,
}

/// Structured comparison between an old baseline ledger and a newly measured epoch.
/// T3 body changes are tracked separately from T2 declaration-identity changes.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EpochMigrationDiff {
    pub old_schema: String,
    pub old_pin_tag: String,
    pub old_pin_commit: String,
    pub old_normalizer: String,
    pub new_identity: T2RunIdentity,
    pub pin_verdict_changes: Vec<MigrationFileChange>,
    pub native_verdict_changes: Vec<MigrationFileChange>,
    pub lost_primary_t2: Vec<MigrationFileChange>,
    pub lost_full_t2: Vec<MigrationFileChange>,
    pub gained_primary_t2: Vec<String>,
    pub gained_full_t2: Vec<String>,
    pub gained_acceptance: Vec<String>,
    pub t3_changes: Vec<MigrationFileChange>,
    pub added_files: Vec<String>,
}

impl EpochMigrationDiff {
    /// Files requiring explicit human-reviewed explanation before publishing:
    /// every Reference verdict change, every lost acceptance, and every lost primary/full T2.
    pub fn unexplained_files(&self) -> Vec<String> {
        let mut missing = BTreeSet::new();
        for change in self
            .pin_verdict_changes
            .iter()
            .chain(self.native_verdict_changes.iter())
            .chain(self.lost_primary_t2.iter())
            .chain(self.lost_full_t2.iter())
        {
            if change
                .explanation
                .as_deref()
                .is_none_or(|text| text.trim().is_empty())
            {
                missing.insert(change.file.clone());
            }
        }
        missing.into_iter().collect()
    }

    pub fn render_markdown(&self, control_summary: &str) -> String {
        let mut out = String::new();
        out.push_str("# T2 Ratchet Baseline Epoch Migration Report\n\n");
        out.push_str(&format!(
            "- Old baseline: schema=`{}` pin_tag=`{}` pin_commit=`{}` normalizer=`{}`\n",
            self.old_schema, self.old_pin_tag, self.old_pin_commit, self.old_normalizer
        ));
        out.push_str(&format!(
            "- New baseline: schema=`{LEDGER_SCHEMA}` pin_tag=`{}` pin_commit=`{}` normalizer=`{}` population_digest=`{}`\n",
            self.new_identity.pin_tag,
            self.new_identity.pin_commit,
            self.new_identity.normalizer.as_str(),
            self.new_identity.population_digest
        ));
        out.push_str(&format!("- Controls: {control_summary}\n\n"));

        let push_section = |out: &mut String, title: &str, items: &[MigrationFileChange]| {
            out.push_str(&format!("## {title} ({})\n\n", items.len()));
            if items.is_empty() {
                out.push_str("None.\n\n");
                return;
            }
            for item in items {
                out.push_str(&format!(
                    "- `{}` ({}): `{}` -> `{}`",
                    item.file, item.family, item.old_value, item.new_value
                ));
                if !item.first_difference.is_empty() {
                    out.push_str(&format!(" | diff: `{}`", item.first_difference));
                }
                if let Some(expl) = &item.explanation {
                    out.push_str(&format!(" | explanation: {expl}"));
                }
                out.push('\n');
            }
            out.push('\n');
        };

        push_section(
            &mut out,
            "Reference Verdict Changes",
            &self.pin_verdict_changes,
        );
        push_section(
            &mut out,
            "Native Acceptance Regressions",
            &self.native_verdict_changes,
        );
        push_section(&mut out, "Lost Primary T2 Identity", &self.lost_primary_t2);
        push_section(&mut out, "Lost Full T2 Identity", &self.lost_full_t2);
        push_section(
            &mut out,
            "T3 Body Changes (Tracked Separately from T2)",
            &self.t3_changes,
        );

        out.push_str(&format!(
            "## Improvements\n\n- Gained acceptance: {}\n- Gained primary T2: {}\n- Gained full T2: {}\n- Added files: {}\n",
            self.gained_acceptance.len(),
            self.gained_primary_t2.len(),
            self.gained_full_t2.len(),
            self.added_files.len(),
        ));
        out
    }
}

/// Typed refusal returned by deliberate baseline migration.
/// Whenever `Err(MigrationError)` is returned, the existing baseline file on disk
/// MUST retain its exact prior bytes.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MigrationError {
    DuplicateObservedFile { files: Vec<String> },
    FalseAccept { files: Vec<String> },
    Inconclusive { files: Vec<String> },
    DroppedFiles { files: Vec<String> },
    FamilyFloorViolation { violations: Vec<String> },
    RowIdentityMismatch { problems: Vec<RatchetProblem> },
    UnexplainedChanges { files: Vec<String> },
    VerificationFailed { problems: Vec<String> },
    Io { stage: &'static str, detail: String },
}

impl MigrationError {
    pub const fn code(&self) -> &'static str {
        match self {
            Self::DuplicateObservedFile { .. } => "MIGRATION_DUPLICATE_OBSERVED_FILE",
            Self::FalseAccept { .. } => "MIGRATION_FALSE_ACCEPT",
            Self::Inconclusive { .. } => "MIGRATION_INCONCLUSIVE",
            Self::DroppedFiles { .. } => "MIGRATION_DROPPED_FILES",
            Self::FamilyFloorViolation { .. } => "MIGRATION_FAMILY_FLOOR_VIOLATION",
            Self::RowIdentityMismatch { .. } => "MIGRATION_ROW_IDENTITY_MISMATCH",
            Self::UnexplainedChanges { .. } => "MIGRATION_UNEXPLAINED_CHANGES",
            Self::VerificationFailed { .. } => "MIGRATION_SELF_VERIFY_FAILED",
            Self::Io { .. } => "MIGRATION_IO_ERROR",
        }
    }
}

impl fmt::Display for MigrationError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::DuplicateObservedFile { files } => write!(
                f,
                "[{}] refusing migration with duplicate observed file(s): {files:?}",
                self.code()
            ),
            Self::FalseAccept { files } => write!(
                f,
                "[{}] refusing migration with false accept(s): {files:?}",
                self.code()
            ),
            Self::Inconclusive { files } => write!(
                f,
                "[{}] refusing migration with inconclusive file(s): {files:?}",
                self.code()
            ),
            Self::DroppedFiles { files } => write!(
                f,
                "[{}] refusing migration that drops baseline file(s): {files:?}",
                self.code()
            ),
            Self::FamilyFloorViolation { violations } => write!(
                f,
                "[{}] refusing migration below family floor(s): {}",
                self.code(),
                violations.join("; ")
            ),
            Self::RowIdentityMismatch { problems } => write!(
                f,
                "[{}] refusing migration with row identity mismatch(es): {}",
                self.code(),
                problems
                    .iter()
                    .map(|p| p.message.as_str())
                    .collect::<Vec<_>>()
                    .join("; ")
            ),
            Self::UnexplainedChanges { files } => write!(
                f,
                "[{}] refusing to publish migration without reviewed explanations for: {files:?}",
                self.code()
            ),
            Self::VerificationFailed { problems } => write!(
                f,
                "[{}] staged new ledger failed self-verification: {}",
                self.code(),
                problems.join("; ")
            ),
            Self::Io { stage, detail } => {
                write!(f, "[{}] migration {stage} failed: {detail}", self.code())
            }
        }
    }
}

impl std::error::Error for MigrationError {}

/// Result of planning an epoch migration in memory before any disk write.
#[derive(Debug, Clone)]
pub struct EpochMigrationPlan {
    pub diff: EpochMigrationDiff,
    pub candidate_ledger: T2RatchetLedger,
}

/// Build an [`EpochMigrationPlan`] comparing `old` against `observed` bound to `new_identity`.
/// Never touches the filesystem; refuses false accepts, inconclusives, dropped files,
/// shrunk family floors, and row identity mismatches.
pub fn plan_epoch_migration<F>(
    old: &T2RatchetLedger,
    new_identity: &T2RunIdentity,
    observed: &[ObservedFileRow],
    reviewed_explanations: &BTreeMap<String, String>,
    owner_for_row: F,
) -> Result<EpochMigrationPlan, MigrationError>
where
    F: Fn(&ObservedFileRow) -> String,
{
    let mut duplicates = Vec::new();
    let mut row_identity_problems = Vec::new();
    let mut false_accepts = Vec::new();
    let mut inconclusives = Vec::new();
    let mut counts_by_family: BTreeMap<String, usize> = BTreeMap::new();
    let mut by_file: BTreeMap<String, &ObservedFileRow> = BTreeMap::new();

    for row in observed {
        if by_file.contains_key(&row.file) {
            duplicates.push(row.file.clone());
            continue;
        }
        if row.source_digest.trim().is_empty() {
            row_identity_problems.push(RatchetProblem::new(
                RatchetProblemKind::RowSourceDigestMismatch,
                Some(row.file.clone()),
                Some("non-empty source_digest".to_owned()),
                Some(row.source_digest.clone()),
                format!("{}: empty source_digest in migration observation", row.file),
            ));
        }
        if row.pin_tag != new_identity.pin_tag {
            row_identity_problems.push(RatchetProblem::new(
                RatchetProblemKind::RowPinTagMismatch,
                Some(row.file.clone()),
                Some(new_identity.pin_tag.clone()),
                Some(row.pin_tag.clone()),
                format!(
                    "{}: expected pin_tag={:?}, observed {:?}",
                    row.file, new_identity.pin_tag, row.pin_tag
                ),
            ));
        }
        if row.pin_commit != new_identity.pin_commit {
            row_identity_problems.push(RatchetProblem::new(
                RatchetProblemKind::RowPinCommitMismatch,
                Some(row.file.clone()),
                Some(new_identity.pin_commit.clone()),
                Some(row.pin_commit.clone()),
                format!(
                    "{}: expected pin_commit={:?}, observed {:?}",
                    row.file, new_identity.pin_commit, row.pin_commit
                ),
            ));
        }
        if row.normalizer != new_identity.normalizer.as_str() {
            row_identity_problems.push(RatchetProblem::new(
                RatchetProblemKind::RowNormalizerMismatch,
                Some(row.file.clone()),
                Some(new_identity.normalizer.as_str().to_owned()),
                Some(row.normalizer.clone()),
                format!(
                    "{}: expected normalizer={:?}, observed {:?}",
                    row.file,
                    new_identity.normalizer.as_str(),
                    row.normalizer
                ),
            ));
        }
        if row.pin_verdict == SideVerdict::Reject && row.native_verdict == SideVerdict::Accept {
            false_accepts.push(row.file.clone());
        }
        if row.pin_verdict == SideVerdict::Inconclusive
            || row.native_verdict == SideVerdict::Inconclusive
        {
            inconclusives.push(row.file.clone());
        }
        *counts_by_family.entry(row.family.clone()).or_default() += 1;
        by_file.insert(row.file.clone(), row);
    }

    if !duplicates.is_empty() {
        return Err(MigrationError::DuplicateObservedFile { files: duplicates });
    }
    if !row_identity_problems.is_empty() {
        return Err(MigrationError::RowIdentityMismatch {
            problems: row_identity_problems,
        });
    }
    if !false_accepts.is_empty() {
        return Err(MigrationError::FalseAccept {
            files: false_accepts,
        });
    }
    if !inconclusives.is_empty() {
        return Err(MigrationError::Inconclusive {
            files: inconclusives,
        });
    }

    let dropped: Vec<String> = old
        .rows
        .keys()
        .filter(|file| !by_file.contains_key(file.as_str()))
        .cloned()
        .collect();
    if !dropped.is_empty() {
        return Err(MigrationError::DroppedFiles { files: dropped });
    }

    let mut floor_violations = Vec::new();
    for (family, floor) in &old.family_floors {
        let count = counts_by_family.get(family).copied().unwrap_or(0);
        if count < *floor {
            floor_violations.push(format!(
                "family {family} observed {count} < prior floor {floor}"
            ));
        }
    }
    if !floor_violations.is_empty() {
        return Err(MigrationError::FamilyFloorViolation {
            violations: floor_violations,
        });
    }

    let mut pin_verdict_changes = Vec::new();
    let mut native_verdict_changes = Vec::new();
    let mut lost_primary_t2 = Vec::new();
    let mut lost_full_t2 = Vec::new();
    let mut gained_primary_t2 = Vec::new();
    let mut gained_full_t2 = Vec::new();
    let mut gained_acceptance = Vec::new();
    let mut t3_changes = Vec::new();
    let mut added_files = Vec::new();
    let mut new_rows = BTreeMap::new();

    for (file, row) in &by_file {
        let explanation = reviewed_explanations.get(file).cloned();
        if let Some(prev) = old.rows.get(file) {
            if prev.pin_verdict != row.pin_verdict {
                pin_verdict_changes.push(MigrationFileChange {
                    file: file.clone(),
                    family: row.family.clone(),
                    old_value: prev.pin_verdict.as_str().to_owned(),
                    new_value: row.pin_verdict.as_str().to_owned(),
                    first_difference: row.first_difference.clone(),
                    explanation: explanation.clone(),
                });
            }
            if prev.native_verdict == SideVerdict::Accept
                && row.native_verdict != SideVerdict::Accept
                && row.pin_verdict == SideVerdict::Accept
            {
                native_verdict_changes.push(MigrationFileChange {
                    file: file.clone(),
                    family: row.family.clone(),
                    old_value: prev.native_verdict.as_str().to_owned(),
                    new_value: row.native_verdict.as_str().to_owned(),
                    first_difference: row.first_difference.clone(),
                    explanation: explanation.clone(),
                });
            } else if prev.native_verdict != SideVerdict::Accept
                && row.native_verdict == SideVerdict::Accept
                && row.pin_verdict == SideVerdict::Accept
            {
                gained_acceptance.push(file.clone());
            }

            if prev.primary_t2 == TierStatus::Identical && row.primary_t2 != TierStatus::Identical {
                lost_primary_t2.push(MigrationFileChange {
                    file: file.clone(),
                    family: row.family.clone(),
                    old_value: prev.primary_t2.as_str().to_owned(),
                    new_value: row.primary_t2.as_str().to_owned(),
                    first_difference: row.first_difference.clone(),
                    explanation: explanation.clone(),
                });
            } else if prev.primary_t2 != TierStatus::Identical
                && row.primary_t2 == TierStatus::Identical
            {
                gained_primary_t2.push(file.clone());
            }

            if prev.full_t2 == TierStatus::Identical && row.full_t2 != TierStatus::Identical {
                lost_full_t2.push(MigrationFileChange {
                    file: file.clone(),
                    family: row.family.clone(),
                    old_value: prev.full_t2.as_str().to_owned(),
                    new_value: row.full_t2.as_str().to_owned(),
                    first_difference: row.first_difference.clone(),
                    explanation: explanation.clone(),
                });
            } else if prev.full_t2 != TierStatus::Identical && row.full_t2 == TierStatus::Identical
            {
                gained_full_t2.push(file.clone());
            }

            if prev.t3 != row.t3 {
                t3_changes.push(MigrationFileChange {
                    file: file.clone(),
                    family: row.family.clone(),
                    old_value: prev.t3.as_str().to_owned(),
                    new_value: row.t3.as_str().to_owned(),
                    first_difference: row.first_difference.clone(),
                    explanation: explanation.clone(),
                });
            }
        } else {
            added_files.push(file.clone());
        }

        new_rows.insert(
            file.clone(),
            T2LedgerRow {
                family: row.family.clone(),
                file: row.file.clone(),
                source_digest: row.source_digest.clone(),
                pin_verdict: row.pin_verdict,
                native_verdict: row.native_verdict,
                primary_t2: row.primary_t2,
                full_t2: row.full_t2,
                t3: row.t3,
                diff_class: row.diff_class.clone(),
                owner_or_note: owner_for_row(row),
            },
        );
    }

    let candidate_ledger = T2RatchetLedger::new(
        new_identity.pin_tag.clone(),
        new_identity.pin_commit.clone(),
        new_identity.normalizer,
        old.family_floors.clone(),
        new_rows,
    );
    if candidate_ledger.population_digest != new_identity.population_digest {
        return Err(MigrationError::RowIdentityMismatch {
            problems: vec![RatchetProblem::new(
                RatchetProblemKind::LedgerPopulationDigestMismatch,
                None,
                Some(new_identity.population_digest.clone()),
                Some(candidate_ledger.population_digest.clone()),
                format!(
                    "candidate migration population_digest mismatch: expected active run population_digest={:?}, observed rows hashed to {:?}",
                    new_identity.population_digest, candidate_ledger.population_digest
                ),
            )],
        });
    }
    let diff = EpochMigrationDiff {
        old_schema: old.schema.clone(),
        old_pin_tag: old.pin_tag.clone(),
        old_pin_commit: old.pin_commit.clone(),
        old_normalizer: old.normalizer_id.clone(),
        new_identity: new_identity.clone(),
        pin_verdict_changes,
        native_verdict_changes,
        lost_primary_t2,
        lost_full_t2,
        gained_primary_t2,
        gained_full_t2,
        gained_acceptance,
        t3_changes,
        added_files,
    };
    Ok(EpochMigrationPlan {
        diff,
        candidate_ledger,
    })
}

fn normalized_path_identity(path: &Path) -> PathBuf {
    if let Ok(canon) = fs::canonicalize(path) {
        return canon;
    }
    if let (Some(parent), Some(name)) = (path.parent(), path.file_name()) {
        let parent_dir = if parent.as_os_str().is_empty() {
            Path::new(".")
        } else {
            parent
        };
        if let Ok(canon_parent) = fs::canonicalize(parent_dir) {
            return canon_parent.join(name);
        }
    }
    path.to_path_buf()
}

/// Execute a deliberate epoch migration atomically.
///
/// * Writes the comparison report to `report_path`.
/// * If `publish` is `false`, leaves `output_ledger_path` untouched (dry-run review mode).
/// * If `publish` is `true`, refuses when any Reference verdict change or lost T2 identity
///   lacks a reviewed explanation, refuses colliding report/backup/output paths, backs up
///   `old_ledger_path` verbatim to `backup_ledger_path`, re-parses and self-verifies the
///   rendered new ledger against `observed`, and publishes via sibling staging file + atomic
///   rename so any failure preserves prior baseline bytes verbatim.
#[allow(clippy::too_many_arguments)]
pub fn execute_epoch_migration(
    plan: &EpochMigrationPlan,
    observed: &[ObservedFileRow],
    old_ledger_path: &Path,
    output_ledger_path: &Path,
    backup_ledger_path: &Path,
    report_path: &Path,
    control_summary: &str,
    publish: bool,
) -> Result<(), MigrationError> {
    let old_id = normalized_path_identity(old_ledger_path);
    let out_id = normalized_path_identity(output_ledger_path);
    let backup_id = normalized_path_identity(backup_ledger_path);
    let report_id = normalized_path_identity(report_path);

    if report_id == old_id || report_id == out_id || report_id == backup_id {
        return Err(MigrationError::Io {
            stage: "validate report path",
            detail: "report_path must be distinct from old, output, and backup ledger paths"
                .to_owned(),
        });
    }
    if publish && backup_id == out_id {
        return Err(MigrationError::Io {
            stage: "validate backup path",
            detail: "backup_ledger_path must be distinct from output_ledger_path so the old baseline is retained"
                .to_owned(),
        });
    }

    if let Some(parent) = report_path.parent()
        && !parent.as_os_str().is_empty()
    {
        fs::create_dir_all(parent).map_err(|e| MigrationError::Io {
            stage: "create report dir",
            detail: e.to_string(),
        })?;
    }
    fs::write(report_path, plan.diff.render_markdown(control_summary)).map_err(|e| {
        MigrationError::Io {
            stage: "write report",
            detail: e.to_string(),
        }
    })?;

    if !publish {
        return Ok(());
    }

    let unexplained = plan.diff.unexplained_files();
    if !unexplained.is_empty() {
        return Err(MigrationError::UnexplainedChanges { files: unexplained });
    }

    let rendered = plan.candidate_ledger.render();
    let parsed =
        T2RatchetLedger::parse(&rendered).map_err(|e| MigrationError::VerificationFailed {
            problems: vec![e.to_string()],
        })?;
    let self_verdict = parsed.verify(&plan.diff.new_identity, observed);
    if !self_verdict.is_clean() {
        return Err(MigrationError::VerificationFailed {
            problems: self_verdict.problems,
        });
    }

    let old_bytes = fs::read(old_ledger_path).map_err(|e| MigrationError::Io {
        stage: "read old baseline for backup",
        detail: format!("{}: {e}", old_ledger_path.display()),
    })?;
    if backup_id != old_id {
        if let Some(parent) = backup_ledger_path.parent()
            && !parent.as_os_str().is_empty()
        {
            fs::create_dir_all(parent).map_err(|e| MigrationError::Io {
                stage: "create backup dir",
                detail: e.to_string(),
            })?;
        }
        let already_same = fs::read(backup_ledger_path)
            .map(|existing| existing == old_bytes)
            .unwrap_or(false);
        if !already_same {
            fs::write(backup_ledger_path, &old_bytes).map_err(|e| MigrationError::Io {
                stage: "write old baseline backup",
                detail: format!("{}: {e}", backup_ledger_path.display()),
            })?;
        }
    }

    if let Some(parent) = output_ledger_path.parent()
        && !parent.as_os_str().is_empty()
    {
        fs::create_dir_all(parent).map_err(|e| MigrationError::Io {
            stage: "create output ledger dir",
            detail: e.to_string(),
        })?;
    }
    let mut staged = output_ledger_path.as_os_str().to_os_string();
    staged.push(format!(".staging.{}", std::process::id()));
    let staged_path = PathBuf::from(staged);
    fs::write(&staged_path, rendered.as_bytes()).map_err(|e| MigrationError::Io {
        stage: "write staged ledger",
        detail: format!("{}: {e}", staged_path.display()),
    })?;
    fs::rename(&staged_path, output_ledger_path).map_err(|e| MigrationError::Io {
        stage: "atomic rename staged ledger",
        detail: format!(
            "{} -> {}: {e}",
            staged_path.display(),
            output_ledger_path.display()
        ),
    })?;
    Ok(())
}

/// Parse a tab-separated reviewed-explanations file (`file\texplanation` per line;
/// blank lines and `#` comments ignored).
pub fn parse_reviewed_explanations(text: &str) -> Result<BTreeMap<String, String>, String> {
    let mut map = BTreeMap::new();
    for (index, line) in text.lines().enumerate() {
        let line_no = index + 1;
        let trimmed = line.trim();
        if trimmed.is_empty() || trimmed.starts_with('#') {
            continue;
        }
        let Some((file, explanation)) = line.split_once('\t') else {
            return Err(format!(
                "explanations:{line_no}: expected `file<TAB>explanation`"
            ));
        };
        let file = file.trim();
        let explanation = explanation.trim();
        if file.is_empty() || explanation.is_empty() {
            return Err(format!("explanations:{line_no}: empty file or explanation"));
        }
        if map
            .insert(file.to_owned(), explanation.to_owned())
            .is_some()
        {
            return Err(format!(
                "explanations:{line_no}: duplicate explanation for {file}"
            ));
        }
    }
    Ok(map)
}
