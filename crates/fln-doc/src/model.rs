//! §16.2 — Receipt-bound Folio document model, Witness-discipline staleness
//! reconciliation, cross-reference validation, deterministic URL slugging,
//! and incremental build caching.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use fln_core::name::{LeafView, Name};

use crate::{DocBlock, DocPage, DocPageKind};

/// Explicit resource bounds governing Folio site building, graph layout, and
/// document rendering (FL-INV-07).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FolioLimits {
    pub max_pages: usize,
    pub max_sections_per_page: usize,
    pub max_blocks_per_section: usize,
    pub max_graph_nodes: usize,
    pub max_bytes_per_page: usize,
    pub max_steps: u64,
}

impl Default for FolioLimits {
    fn default() -> Self {
        Self {
            max_pages: 131_072,
            max_sections_per_page: 2_048,
            max_blocks_per_section: 8_192,
            max_graph_nodes: 512,
            max_bytes_per_page: 16 * 1024 * 1024,
            max_steps: 4_000_000,
        }
    }
}

/// Typed non-answer reason for Folio operations (FL-INV-07).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FolioInconclusive {
    Cancelled,
    PageLimit,
    SectionLimit,
    BlockLimit,
    GraphLimit,
    ByteLimit,
    StepLimit,
}

impl fmt::Display for FolioInconclusive {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Cancelled => write!(f, "cancelled"),
            Self::PageLimit => write!(f, "page limit exceeded"),
            Self::SectionLimit => write!(f, "section limit exceeded"),
            Self::BlockLimit => write!(f, "block limit exceeded"),
            Self::GraphLimit => write!(f, "graph node limit exceeded"),
            Self::ByteLimit => write!(f, "page byte limit exceeded"),
            Self::StepLimit => write!(f, "step limit exceeded"),
        }
    }
}

/// Typed Folio errors separating structural/integrity/IO failures from
/// bounded resource/cancellation stops (FL-INV-07).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FolioError {
    DuplicatePage { kind: DocPageKind, name: Name },
    DanglingCrossRef { from: Name, target: Name },
    UnsafeOutputPath(String),
    Io(String),
    Inconclusive(FolioInconclusive),
}

impl From<FolioInconclusive> for FolioError {
    fn from(value: FolioInconclusive) -> Self {
        Self::Inconclusive(value)
    }
}

impl fmt::Display for FolioError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::DuplicatePage { kind, name } => {
                write!(
                    f,
                    "duplicate folio page ({kind}) `{}`",
                    name.to_display_string()
                )
            }
            Self::DanglingCrossRef { from, target } => write!(
                f,
                "dangling cross-reference from `{}` to `{}`",
                from.to_display_string(),
                target.to_display_string()
            ),
            Self::UnsafeOutputPath(msg) => write!(f, "unsafe output path: {msg}"),
            Self::Io(msg) => write!(f, "folio I/O failure: {msg}"),
            Self::Inconclusive(reason) => write!(f, "folio operation inconclusive: {reason}"),
        }
    }
}

/// Freshness audit result for a single [`DocPage`] under Witness discipline
/// (§16.2, §20.4).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PageFreshnessReport {
    pub page_name: Name,
    pub logical_root_matches: bool,
    pub checked_excerpts: usize,
    pub unverified_excerpts: usize,
    pub invalid_receipts: Vec<[u8; 32]>,
    /// Final freshness flag: `true` iff root drifted OR any receipt is missing from `valid_receipts`.
    pub is_stale: bool,
}

/// Reconcile a [`DocPage`]'s `stale` flag against the current environment
/// `current_logical_root` and the authoritative set of `valid_receipts`.
///
/// Witness law (§16.2 / §20.4): a source change or invalidated receipt marks
/// the page `stale = true` rather than leaving a `"verified"` badge lying!
pub fn reconcile_page_freshness(
    page: &mut DocPage,
    current_logical_root: [u8; 32],
    valid_receipts: &BTreeSet<[u8; 32]>,
) -> PageFreshnessReport {
    let logical_root_matches = page.logical_root == current_logical_root;
    let mut checked_excerpts = 0usize;
    let mut unverified_excerpts = 0usize;
    let mut invalid_receipts = Vec::new();

    for sec in &page.sections {
        for blk in &sec.blocks {
            if let DocBlock::SourceExcerpt { receipt, .. } = blk {
                match receipt {
                    Some(r) => {
                        if valid_receipts.contains(r) {
                            checked_excerpts += 1;
                        } else {
                            invalid_receipts.push(*r);
                        }
                    }
                    None => {
                        unverified_excerpts += 1;
                    }
                }
            }
        }
    }

    let is_stale = !logical_root_matches || !invalid_receipts.is_empty();
    page.stale = is_stale;

    PageFreshnessReport {
        page_name: page.name.clone(),
        logical_root_matches,
        checked_excerpts,
        unverified_excerpts,
        invalid_receipts,
        is_stale,
    }
}

/// Preserve Lean's quoted component boundaries in headings and link labels.
pub fn page_name(name: &Name) -> String {
    fln_core::name::identifier::to_identifier_string(name, usize::MAX)
        .unwrap_or_else(|_| name.to_display_string())
}

/// Stable file stem for a page. Preserve existing URLs for ordinary dotted
/// identifiers. A quoted dot, empty component or numeric node needs its own
/// structural encoding because display text loses the component boundaries.
pub fn slug_for_page(kind: DocPageKind, name: &Name) -> String {
    let prefix = match kind {
        DocPageKind::Module => "mod",
        DocPageKind::Declaration => "decl",
        DocPageKind::InstanceIndex => "inst",
        DocPageKind::Package => "pkg",
    };
    let raw = name.to_display_string();
    let mut safe = String::with_capacity(raw.len().min(64));
    for ch in raw.chars().take(64) {
        if ch.is_ascii_alphanumeric() || ch == '-' || ch == '_' {
            safe.push(ch);
        } else if ch == '.' {
            safe.push('_');
        } else {
            safe.push('-');
        }
    }
    let safe = safe.trim_matches(|c| c == '.' || c == '-' || c == '_');
    let stem = if safe.is_empty() { "anon" } else { safe };

    let mut hash_input = Vec::with_capacity(prefix.len() + 1 + raw.len());
    hash_input.extend_from_slice(prefix.as_bytes());
    let mut cursor = name.clone();
    while let LeafView::Str(part) = cursor.leaf_view() {
        if part.is_empty() || part.contains('.') {
            break;
        }
        cursor = cursor.parent();
    }
    let ordinary = cursor.is_anonymous() && !name.is_anonymous();
    if ordinary {
        hash_input.push(b':');
        hash_input.extend_from_slice(raw.as_bytes());
    } else {
        // A separate domain and length-delimited components, leaf first.
        hash_input.push(0);
        cursor = name.clone();
        loop {
            match cursor.leaf_view() {
                LeafView::Anonymous => break,
                LeafView::Str(part) => {
                    hash_input.push(1);
                    hash_input.extend_from_slice(&(part.len() as u64).to_le_bytes());
                    hash_input.extend_from_slice(part.as_bytes());
                }
                LeafView::Num(n) => {
                    hash_input.push(2);
                    hash_input.push(u8::from(cursor.component_overflowed()));
                    hash_input.extend_from_slice(&n.to_le_bytes());
                }
            }
            cursor = cursor.parent();
        }
    }
    let digest = sha256(&hash_input);
    let suffix = hex_prefix(&digest, if ordinary { 4 } else { 16 });
    format!("{prefix}-{stem}-{suffix}")
}

/// Canonical site collection enforcing unique `(DocPageKind, Name)` identities,
/// deterministic iteration order, and cross-reference validation.
#[derive(Debug, Clone, Default)]
pub struct FolioSite {
    pub title: String,
    pub current_logical_root: [u8; 32],
    pages: BTreeMap<(u8, Name), DocPage>,
    known_names: BTreeSet<Name>,
}

impl FolioSite {
    pub fn new(title: impl Into<String>, current_logical_root: [u8; 32]) -> Self {
        Self {
            title: title.into(),
            current_logical_root,
            pages: BTreeMap::new(),
            known_names: BTreeSet::new(),
        }
    }

    pub fn len(&self) -> usize {
        self.pages.len()
    }

    pub fn is_empty(&self) -> bool {
        self.pages.is_empty()
    }

    pub fn pages(&self) -> impl Iterator<Item = &DocPage> {
        self.pages.values()
    }

    pub fn pages_mut(&mut self) -> impl Iterator<Item = &mut DocPage> {
        self.pages.values_mut()
    }

    /// Add a documentation page under explicit `limits`, rejecting duplicates.
    pub fn add_page(&mut self, page: DocPage, limits: FolioLimits) -> Result<(), FolioError> {
        if self.pages.len() >= limits.max_pages {
            return Err(FolioInconclusive::PageLimit.into());
        }
        if page.sections.len() > limits.max_sections_per_page {
            return Err(FolioInconclusive::SectionLimit.into());
        }
        for sec in &page.sections {
            if sec.blocks.len() > limits.max_blocks_per_section {
                return Err(FolioInconclusive::BlockLimit.into());
            }
            for blk in &sec.blocks {
                if let DocBlock::Graph { nodes, .. } = blk
                    && nodes.len() > limits.max_graph_nodes
                {
                    return Err(FolioInconclusive::GraphLimit.into());
                }
            }
        }
        let key = (page_kind_tag(page.kind), page.name.clone());
        if self.pages.contains_key(&key) {
            return Err(FolioError::DuplicatePage {
                kind: page.kind,
                name: page.name,
            });
        }
        self.known_names.insert(page.name.clone());
        self.pages.insert(key, page);
        Ok(())
    }

    /// Reconcile freshness for every page in the site against `current_logical_root`
    /// and `valid_receipts`.
    pub fn reconcile_all_freshness(
        &mut self,
        valid_receipts: &BTreeSet<[u8; 32]>,
    ) -> Vec<PageFreshnessReport> {
        let root = self.current_logical_root;
        self.pages
            .values_mut()
            .map(|p| reconcile_page_freshness(p, root, valid_receipts))
            .collect()
    }

    /// A typed page link must resolve locally at the requested kind. Generic
    /// references can also name an externally known declaration.
    pub fn validate_cross_refs(
        &self,
        external_known_names: &BTreeSet<Name>,
    ) -> Result<(), FolioError> {
        for page in self.pages.values() {
            for sec in &page.sections {
                for blk in &sec.blocks {
                    let target = match blk {
                        DocBlock::CrossRef { target, .. }
                            if !self.known_names.contains(target)
                                && !external_known_names.contains(target) =>
                        {
                            target
                        }
                        DocBlock::PageRef { kind, target, .. }
                            if !self
                                .pages
                                .contains_key(&(page_kind_tag(*kind), target.clone())) =>
                        {
                            target
                        }
                        _ => continue,
                    };
                    return Err(FolioError::DanglingCrossRef {
                        from: page.name.clone(),
                        target: target.clone(),
                    });
                }
            }
        }
        Ok(())
    }

    /// Resolve a target `Name` to its canonical HTML filename (`<slug>.html`) if
    /// present in the site (preferring `Declaration`, then `Module`, `InstanceIndex`, `Package`).
    pub fn resolve_html_href(&self, target: &Name) -> Option<String> {
        for kind in [
            DocPageKind::Declaration,
            DocPageKind::Module,
            DocPageKind::InstanceIndex,
            DocPageKind::Package,
        ] {
            let key = (page_kind_tag(kind), target.clone());
            if self.pages.contains_key(&key) {
                return Some(format!("{}.html", slug_for_page(kind, target)));
            }
        }
        None
    }
}

/// Incremental render digest cache keyed by page slug so unchanged pages are
/// skipped cleanly in incremental Folio passes (§16.2).
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct FolioBuildCache {
    pub rendered_digests: BTreeMap<String, [u8; 32]>,
}

pub(crate) const fn page_kind_tag(kind: DocPageKind) -> u8 {
    match kind {
        DocPageKind::Package => 0,
        DocPageKind::Module => 1,
        DocPageKind::Declaration => 2,
        DocPageKind::InstanceIndex => 3,
    }
}

/// Format a 32-byte digest as 64 lowercase hex characters.
pub fn hex_32(bytes: &[u8; 32]) -> String {
    hex_prefix(bytes, 32)
}

pub(crate) fn hex_prefix(bytes: &[u8], count: usize) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let take = count.min(bytes.len());
    let mut s = String::with_capacity(take * 2);
    for &b in &bytes[..take] {
        s.push(HEX[(b >> 4) as usize] as char);
        s.push(HEX[(b & 0x0f) as usize] as char);
    }
    s
}

/// Self-contained FIPS 180-4 SHA-256 (zero external dependencies).
pub(crate) fn sha256(data: &[u8]) -> [u8; 32] {
    const K: [u32; 64] = [
        0x428a_2f98,
        0x7137_4491,
        0xb5c0_fbcf,
        0xe9b5_dba5,
        0x3956_c25b,
        0x59f1_11f1,
        0x923f_82a4,
        0xab1c_5ed5,
        0xd807_aa98,
        0x1283_5b01,
        0x2431_85be,
        0x550c_7dc3,
        0x72be_5d74,
        0x80de_b1fe,
        0x9bdc_06a7,
        0xc19b_f174,
        0xe49b_69c1,
        0xefbe_4786,
        0x0fc1_9dc6,
        0x240c_a1cc,
        0x2de9_2c6f,
        0x4a74_84aa,
        0x5cb0_a9dc,
        0x76f9_88da,
        0x983e_5152,
        0xa831_c66d,
        0xb003_27c8,
        0xbf59_7fc7,
        0xc6e0_0bf3,
        0xd5a7_9147,
        0x06ca_6351,
        0x1429_2967,
        0x27b7_0a85,
        0x2e1b_2138,
        0x4d2c_6dfc,
        0x5338_0d13,
        0x650a_7354,
        0x766a_0abb,
        0x81c2_c92e,
        0x9272_2c85,
        0xa2bf_e8a1,
        0xa81a_664b,
        0xc24b_8b70,
        0xc76c_51a3,
        0xd192_e819,
        0xd699_0624,
        0xf40e_3585,
        0x106a_a070,
        0x19a4_c116,
        0x1e37_6c08,
        0x2748_774c,
        0x34b0_bcb5,
        0x391c_0cb3,
        0x4ed8_aa4a,
        0x5b9c_ca4f,
        0x682e_6ff3,
        0x748f_82ee,
        0x78a5_636f,
        0x84c8_7814,
        0x8cc7_0208,
        0x90be_fffa,
        0xa450_6ceb,
        0xbef9_a3f7,
        0xc671_78f2,
    ];
    let mut h: [u32; 8] = [
        0x6a09_e667,
        0xbb67_ae85,
        0x3c6e_f372,
        0xa54f_f53a,
        0x510e_527f,
        0x9b05_688c,
        0x1f83_d9ab,
        0x5be0_cd19,
    ];
    let bit_len = (data.len() as u64).wrapping_mul(8);
    let mut padded = Vec::with_capacity((data.len() + 9 + 63) & !63);
    padded.extend_from_slice(data);
    padded.push(0x80);
    while (padded.len() % 64) != 56 {
        padded.push(0);
    }
    padded.extend_from_slice(&bit_len.to_be_bytes());

    for block in padded.as_chunks::<64>().0 {
        let mut w = [0u32; 64];
        for i in 0..16 {
            w[i] = u32::from_be_bytes([
                block[i * 4],
                block[i * 4 + 1],
                block[i * 4 + 2],
                block[i * 4 + 3],
            ]);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16]
                .wrapping_add(s0)
                .wrapping_add(w[i - 7])
                .wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = h;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let t1 = hh
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add(K[i])
                .wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let t2 = s0.wrapping_add(maj);

            hh = g;
            g = f;
            f = e;
            e = d.wrapping_add(t1);
            d = c;
            c = b;
            b = a;
            a = t1.wrapping_add(t2);
        }
        h[0] = h[0].wrapping_add(a);
        h[1] = h[1].wrapping_add(b);
        h[2] = h[2].wrapping_add(c);
        h[3] = h[3].wrapping_add(d);
        h[4] = h[4].wrapping_add(e);
        h[5] = h[5].wrapping_add(f);
        h[6] = h[6].wrapping_add(g);
        h[7] = h[7].wrapping_add(hh);
    }

    let mut out = [0u8; 32];
    for (i, word) in h.iter().enumerate() {
        out[i * 4..i * 4 + 4].copy_from_slice(&word.to_be_bytes());
    }
    out
}
