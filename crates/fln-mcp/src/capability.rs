//! §16.3 — Macaroon-style attenuable capability tokens, default-off write-tool
//! enforcement, idempotency cache, budget gates, and provenance-stamped robot
//! tool dispatch.

use std::collections::{BTreeMap, BTreeSet};

use crate::snapshot::{SNAPSHOT_CODEC_VERSION, ct_eq_32, hmac_sha256, sha256, write_str};
use crate::{
    DataGrade, McpError, McpInconclusive, McpTool, ResourceFacts, ToolBudget, ToolRequest,
    ToolResponse,
};

/// Consensus checking policy requested or mandated by a macaroon credential (§8.3c, §16.3).
///
/// Ordered from weakest to strongest so caveat attenuation can strictly
/// strengthen (`max`) and never weaken a policy.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ConsensusPolicy {
    /// Standard sampling cross-check policy.
    Standard,
    /// Full dual-checker consensus on every newly admitted declaration.
    Strict,
    /// Release-grade full-closure consensus with transparency-log receipt.
    Release,
}

impl ConsensusPolicy {
    pub const fn tag(self) -> u8 {
        match self {
            Self::Standard => 0,
            Self::Strict => 1,
            Self::Release => 2,
        }
    }
}

/// Root HMAC key held by an Envoy authority for minting and verifying
/// attenuable capability tokens.
#[derive(Clone, PartialEq, Eq)]
pub struct MacaroonSecret([u8; 32]);

impl MacaroonSecret {
    pub const fn from_bytes(bytes: [u8; 32]) -> Self {
        Self(bytes)
    }

    pub const fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }
}

impl std::fmt::Debug for MacaroonSecret {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("MacaroonSecret([REDACTED])")
    }
}

/// Base authority scope baked into a freshly minted [`CapabilityToken`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CapabilityScope {
    /// Allowed environment logical roots (`None` = unrestricted; `Some(set)` = closed allowlist).
    pub allowed_env_roots: Option<BTreeSet<[u8; 32]>>,
    /// Maximum tool budget envelope permitted under this credential.
    pub max_budget: ToolBudget,
    /// Maximum expanded-weight budget (metaprogram/tactic search nodes).
    pub max_expanded_weight: u64,
    /// Allowed MCP read/query/proving tools.
    pub allowed_tools: BTreeSet<McpTool>,
    /// Whether explicit write-to-file tools may ever be invoked (default `false`).
    pub allow_write_tools: bool,
    /// Minimum consensus checking policy enforced for any check/tactic verification.
    pub min_consensus: ConsensusPolicy,
}

impl Default for CapabilityScope {
    fn default() -> Self {
        Self {
            allowed_env_roots: None,
            max_budget: ToolBudget::default(),
            max_expanded_weight: 100_000,
            allowed_tools: BTreeSet::from([
                McpTool::GoalState,
                McpTool::ApplyTactic,
                McpTool::SearchLemmas,
                McpTool::CheckTerm,
                McpTool::Eval,
                McpTool::GetCertificate,
                McpTool::LedgerQuery,
                McpTool::TraceQuery,
            ]),
            allow_write_tools: false,
            min_consensus: ConsensusPolicy::Standard,
        }
    }
}

/// Monotonic attenuation caveat appended to a [`CapabilityToken`] without
/// needing the root [`MacaroonSecret`] (delegatable multi-tenant authority).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Caveat {
    /// Narrow allowed environment roots via set intersection.
    RestrictEnvRoots(BTreeSet<[u8; 32]>),
    /// Lower each budget dimension via component-wise `min`.
    RestrictBudget(ToolBudget),
    /// Lower maximum expanded weight via `min`.
    RestrictExpandedWeight(u64),
    /// Narrow allowed MCP tools via set intersection.
    RestrictTools(BTreeSet<McpTool>),
    /// Permanently disable write-to-file tools for this token and all delegations.
    DenyWriteTools,
    /// Strengthen minimum consensus checking policy via `max`.
    RequireMinConsensus(ConsensusPolicy),
    /// Reject invocations once the authority's logical epoch exceeds `max_epoch`.
    ExpiresAtEpoch(u64),
}

/// Effective resolved capability after verifying a [`CapabilityToken`]'s HMAC
/// chain and intersecting all caveats monotonically.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ResolvedCapability {
    pub token_id: String,
    pub scope: CapabilityScope,
    pub expires_at_epoch: Option<u64>,
    pub caveat_count: usize,
}

impl ResolvedCapability {
    pub fn permits_env_root(&self, env_root: &[u8; 32]) -> bool {
        match &self.scope.allowed_env_roots {
            None => true,
            Some(roots) => roots.contains(env_root),
        }
    }

    pub fn permits_tool(&self, tool: McpTool) -> bool {
        self.scope.allowed_tools.contains(&tool)
    }

    pub fn permits_budget(&self, requested: ToolBudget) -> bool {
        requested.wall_ms <= self.scope.max_budget.wall_ms
            && requested.memory_bytes <= self.scope.max_budget.memory_bytes
            && requested.heartbeats <= self.scope.max_budget.heartbeats
    }

    pub fn permits_expanded_weight(&self, expanded_weight: u64) -> bool {
        expanded_weight <= self.scope.max_expanded_weight
    }
}

/// Macaroon-style attenuable capability token (§16.3).
///
/// Any holder may call [`CapabilityToken::attenuate`] to derive a strictly
/// narrower credential for a sub-agent without possessing [`MacaroonSecret`].
/// Widening, dropping caveats, reordering caveats, or modifying the base scope
/// breaks the chained HMAC-SHA256 signature and is rejected on verification.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CapabilityToken {
    pub token_id: String,
    pub base_scope: CapabilityScope,
    pub caveats: Vec<Caveat>,
    pub tag: [u8; 32],
}

impl CapabilityToken {
    /// Mint a new root capability token under `secret`.
    pub fn mint(
        secret: &MacaroonSecret,
        token_id: impl Into<String>,
        base_scope: CapabilityScope,
    ) -> Self {
        let token_id = token_id.into();
        let encoded_base = encode_base_scope(&token_id, &base_scope);
        let tag = hmac_sha256(secret.as_bytes(), &encoded_base);
        Self {
            token_id,
            base_scope,
            caveats: Vec::new(),
            tag,
        }
    }

    /// Delegate a strictly narrower token by chaining `caveat` onto `self.tag`
    /// via HMAC-SHA256 (requires NO root secret).
    #[must_use]
    pub fn attenuate(&self, caveat: Caveat) -> Self {
        let caveat_bytes = encode_caveat(&caveat);
        let next_tag = hmac_sha256(&self.tag, &caveat_bytes);
        let mut caveats = self.caveats.clone();
        caveats.push(caveat);
        Self {
            token_id: self.token_id.clone(),
            base_scope: self.base_scope.clone(),
            caveats,
            tag: next_tag,
        }
    }

    /// Cryptographically verify the entire caveat chain against `secret` and
    /// monotonically intersect all caveats into a [`ResolvedCapability`].
    pub fn verify_and_resolve(
        &self,
        secret: &MacaroonSecret,
        current_epoch: u64,
    ) -> Result<ResolvedCapability, McpError> {
        let mut expected_tag = hmac_sha256(
            secret.as_bytes(),
            &encode_base_scope(&self.token_id, &self.base_scope),
        );
        for caveat in &self.caveats {
            expected_tag = hmac_sha256(&expected_tag, &encode_caveat(caveat));
        }
        if !ct_eq_32(&expected_tag, &self.tag) {
            return Err(McpError::Unauthorized(
                "invalid capability token HMAC signature".to_owned(),
            ));
        }

        let mut scope = self.base_scope.clone();
        let mut expires_at_epoch: Option<u64> = None;

        for caveat in &self.caveats {
            match caveat {
                Caveat::RestrictEnvRoots(allowed) => {
                    scope.allowed_env_roots = Some(match &scope.allowed_env_roots {
                        None => allowed.clone(),
                        Some(prev) => prev.intersection(allowed).copied().collect(),
                    });
                }
                Caveat::RestrictBudget(b) => {
                    scope.max_budget = ToolBudget {
                        wall_ms: scope.max_budget.wall_ms.min(b.wall_ms),
                        memory_bytes: scope.max_budget.memory_bytes.min(b.memory_bytes),
                        heartbeats: scope.max_budget.heartbeats.min(b.heartbeats),
                    };
                }
                Caveat::RestrictExpandedWeight(w) => {
                    scope.max_expanded_weight = scope.max_expanded_weight.min(*w);
                }
                Caveat::RestrictTools(tools) => {
                    scope.allowed_tools =
                        scope.allowed_tools.intersection(tools).copied().collect();
                }
                Caveat::DenyWriteTools => {
                    scope.allow_write_tools = false;
                }
                Caveat::RequireMinConsensus(policy) => {
                    if *policy > scope.min_consensus {
                        scope.min_consensus = *policy;
                    }
                }
                Caveat::ExpiresAtEpoch(max_ep) => {
                    expires_at_epoch = Some(match expires_at_epoch {
                        Some(prev) => prev.min(*max_ep),
                        None => *max_ep,
                    });
                }
            }
        }

        if let Some(max_ep) = expires_at_epoch
            && current_epoch > max_ep
        {
            return Err(McpError::Unauthorized(format!(
                "capability token expired at epoch {max_ep} (current epoch {current_epoch})"
            )));
        }

        Ok(ResolvedCapability {
            token_id: self.token_id.clone(),
            scope,
            expires_at_epoch,
            caveat_count: self.caveats.len(),
        })
    }
}

/// Explicit write-to-file actions gated behind default-off configuration,
/// macaroon `allow_write_tools`, idempotency keys, and preconditions (§16.3).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum WriteToolAction {
    ApplyFilePatch {
        relative_path: String,
        patch_digest: [u8; 32],
    },
    WriteArtifact {
        artifact_key: String,
        content_digest: [u8; 32],
    },
}

/// Request envelope for an explicit write-to-file tool invocation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WriteToolRequest {
    pub action: WriteToolAction,
    pub idempotency_key: String,
    pub precondition_env_root: [u8; 32],
    pub budget: ToolBudget,
}

/// Provenance metadata stamped onto every Envoy robot response (§16.3).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ToolProvenance {
    pub schema_version: u32,
    pub epoch: u64,
    pub profile_id: String,
    pub request_id: u64,
    pub token_id: String,
    pub env_root: [u8; 32],
    pub consensus_policy: ConsensusPolicy,
    /// Non-`None` iff the result carries kernel/checker verification evidence.
    pub receipt_digest: Option<[u8; 32]>,
    pub replayed_from_idempotency: bool,
}

/// Outcome returned by an Envoy tool handler to [`EnvoyDispatcher`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HandlerOutput<T> {
    pub payload: T,
    pub resources: ResourceFacts,
    /// Must be `Some(digest)` for the dispatcher to stamp `DataGrade::Verified`.
    pub receipt_digest: Option<[u8; 32]>,
    pub resulting_snapshot_id: Option<u64>,
    /// When a tool (such as `fln_check_source`) admits a new environment root,
    /// the dispatcher verifies capability scope for this root and stamps it as
    /// `provenance.env_root` instead of leaving the pre-call root.
    pub resulting_env_root: Option<[u8; 32]>,
}

/// Provenance-stamped robot response envelope returned by [`EnvoyDispatcher`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RobotToolResult<T> {
    pub response: ToolResponse,
    pub provenance: ToolProvenance,
    pub payload: T,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct CachedReply {
    request_fingerprint: [u8; 32],
    response: ToolResponse,
    provenance: ToolProvenance,
    payload_digest: [u8; 32],
    payload_text: Option<String>,
}

/// Capability-gated, budget-checked, idempotency-aware MCP dispatcher (§16.3).
#[derive(Debug, Clone)]
pub struct EnvoyDispatcher {
    secret: MacaroonSecret,
    epoch: u64,
    profile_id: String,
    /// Write-to-file tools are **default-off** (§16.3).
    allow_write_tools: bool,
    next_request_id: u64,
    /// Scoped per `(token_id, idempotency_key)` so separate tenants cannot
    /// collide on or probe each other's idempotency keys.
    idempotency_cache: BTreeMap<(String, String), CachedReply>,
}

impl EnvoyDispatcher {
    /// Create a new dispatcher with write-to-file tools disabled by default.
    pub fn new(secret: MacaroonSecret, epoch: u64, profile_id: impl Into<String>) -> Self {
        Self {
            secret,
            epoch,
            profile_id: profile_id.into(),
            allow_write_tools: false,
            next_request_id: 1,
            idempotency_cache: BTreeMap::new(),
        }
    }

    /// Explicitly opt into write-to-file tools (must ALSO be permitted by the
    /// caller's verified capability token).
    pub fn set_allow_write_tools(&mut self, allow: bool) {
        self.allow_write_tools = allow;
    }

    pub fn allow_write_tools(&self) -> bool {
        self.allow_write_tools
    }

    pub fn epoch(&self) -> u64 {
        self.epoch
    }

    /// Enforce an attested capability token's `max_expanded_weight` ceiling.
    pub fn check_expanded_weight(
        &self,
        resolved: &ResolvedCapability,
        expanded_weight: u64,
    ) -> Result<(), McpError> {
        if !resolved.permits_expanded_weight(expanded_weight) {
            return Err(McpInconclusive::BudgetExceeded.into());
        }
        Ok(())
    }

    /// Authorize and dispatch a read/proving MCP tool call with strict
    /// macaroon verification, budget enforcement, idempotency checking, and
    /// anti-laundering `DataGrade` stamping (`Verified` iff `receipt_digest.is_some()`).
    pub fn dispatch_tool<T, F>(
        &mut self,
        token: &CapabilityToken,
        request: &ToolRequest,
        env_root: [u8; 32],
        requested_consensus: ConsensusPolicy,
        handler: F,
    ) -> Result<RobotToolResult<T>, McpError>
    where
        F: FnOnce(&ResolvedCapability) -> Result<HandlerOutput<T>, McpError>,
    {
        let resolved = token.verify_and_resolve(&self.secret, self.epoch)?;
        if !resolved.permits_env_root(&env_root) {
            return Err(McpError::Unauthorized(
                "environment root outside capability scope".to_owned(),
            ));
        }
        if !resolved.permits_tool(request.tool) {
            return Err(McpError::Unauthorized(format!(
                "tool `{}` not permitted by capability token",
                request.tool
            )));
        }
        if !resolved.permits_budget(request.budget) {
            return Err(McpError::Unauthorized(
                "requested tool budget exceeds capability envelope".to_owned(),
            ));
        }

        // Enforce minimum consensus policy required by the capability chain.
        let effective_consensus = requested_consensus.max(resolved.scope.min_consensus);

        let req_fp = fingerprint_tool_request(request, &env_root, effective_consensus);
        if let Some(ref key) = request.idempotency_key {
            if key.trim().is_empty() {
                return Err(McpError::PreconditionFailed(
                    "tool idempotency_key must not be empty or whitespace".to_owned(),
                ));
            }
            if let Some(prev) = self
                .idempotency_cache
                .get(&(resolved.token_id.clone(), key.clone()))
                && !ct_eq_32(&prev.request_fingerprint, &req_fp)
            {
                return Err(McpError::PreconditionFailed(format!(
                    "idempotency key `{key}` reused with mismatched request parameters"
                )));
            }
        }

        let output = handler(&resolved)?;
        check_resources_within_budget(output.resources, request.budget)?;

        let effective_env_root = match output.resulting_env_root {
            Some(next_root) => {
                if !resolved.permits_env_root(&next_root) {
                    return Err(McpError::Unauthorized(
                        "resulting environment root outside capability scope".to_owned(),
                    ));
                }
                next_root
            }
            None => env_root,
        };

        // Anti-laundering law: `DataGrade::Verified` is stamped ONLY when a
        // kernel/checker receipt digest is present.
        let grade = if output.receipt_digest.is_some() {
            DataGrade::Verified
        } else {
            DataGrade::Provisional
        };

        let request_id = self.next_request_id;
        self.next_request_id = self.next_request_id.saturating_add(1);

        let response = ToolResponse {
            tool: request.tool,
            grade,
            snapshot_id: output.resulting_snapshot_id.or(request.snapshot_id),
            resources: output.resources,
        };
        let token_id = resolved.token_id.clone();
        let provenance = ToolProvenance {
            schema_version: SNAPSHOT_CODEC_VERSION,
            epoch: self.epoch,
            profile_id: self.profile_id.clone(),
            request_id,
            token_id: resolved.token_id,
            env_root: effective_env_root,
            consensus_policy: effective_consensus,
            receipt_digest: output.receipt_digest,
            replayed_from_idempotency: false,
        };

        if let Some(ref key) = request.idempotency_key {
            self.idempotency_cache
                .entry((token_id, key.clone()))
                .or_insert_with(|| CachedReply {
                    request_fingerprint: req_fp,
                    response: response.clone(),
                    provenance: provenance.clone(),
                    payload_digest: output.receipt_digest.unwrap_or([0u8; 32]),
                    payload_text: None,
                });
        }

        Ok(RobotToolResult {
            response,
            provenance,
            payload: output.payload,
        })
    }

    /// Like [`dispatch_tool`], but binds `args_digest` into the request
    /// fingerprint and replays the exact cached `String` reply when an
    /// identical `(token_id, idempotency_key)` retry arrives, without
    /// re-executing `handler` or allocating duplicate store state.
    pub fn dispatch_tool_idempotent<F>(
        &mut self,
        token: &CapabilityToken,
        request: &ToolRequest,
        env_root: [u8; 32],
        args_digest: [u8; 32],
        requested_consensus: ConsensusPolicy,
        handler: F,
    ) -> Result<RobotToolResult<String>, McpError>
    where
        F: FnOnce(&ResolvedCapability) -> Result<HandlerOutput<String>, McpError>,
    {
        let resolved = token.verify_and_resolve(&self.secret, self.epoch)?;
        if !resolved.permits_env_root(&env_root) {
            return Err(McpError::Unauthorized(
                "environment root outside capability scope".to_owned(),
            ));
        }
        if !resolved.permits_tool(request.tool) {
            return Err(McpError::Unauthorized(format!(
                "tool `{}` not permitted by capability token",
                request.tool
            )));
        }
        if !resolved.permits_budget(request.budget) {
            return Err(McpError::Unauthorized(
                "requested tool budget exceeds capability envelope".to_owned(),
            ));
        }

        let effective_consensus = requested_consensus.max(resolved.scope.min_consensus);
        let req_fp = fingerprint_tool_request_with_args(
            request,
            &env_root,
            &args_digest,
            effective_consensus,
        );

        if let Some(ref key) = request.idempotency_key {
            if key.trim().is_empty() {
                return Err(McpError::PreconditionFailed(
                    "tool idempotency_key must not be empty or whitespace".to_owned(),
                ));
            }
            if let Some(prev) = self
                .idempotency_cache
                .get(&(resolved.token_id.clone(), key.clone()))
            {
                if !ct_eq_32(&prev.request_fingerprint, &req_fp) {
                    return Err(McpError::PreconditionFailed(format!(
                        "idempotency key `{key}` reused with mismatched request parameters"
                    )));
                }
                if let Some(ref cached_text) = prev.payload_text {
                    let mut prov = prev.provenance.clone();
                    prov.replayed_from_idempotency = true;
                    return Ok(RobotToolResult {
                        response: prev.response.clone(),
                        provenance: prov,
                        payload: cached_text.clone(),
                    });
                }
            }
        }

        let output = handler(&resolved)?;
        check_resources_within_budget(output.resources, request.budget)?;

        let effective_env_root = match output.resulting_env_root {
            Some(next_root) => {
                if !resolved.permits_env_root(&next_root) {
                    return Err(McpError::Unauthorized(
                        "resulting environment root outside capability scope".to_owned(),
                    ));
                }
                next_root
            }
            None => env_root,
        };

        let grade = if output.receipt_digest.is_some() {
            DataGrade::Verified
        } else {
            DataGrade::Provisional
        };

        let request_id = self.next_request_id;
        self.next_request_id = self.next_request_id.saturating_add(1);

        let response = ToolResponse {
            tool: request.tool,
            grade,
            snapshot_id: output.resulting_snapshot_id.or(request.snapshot_id),
            resources: output.resources,
        };
        let token_id = resolved.token_id.clone();
        let provenance = ToolProvenance {
            schema_version: SNAPSHOT_CODEC_VERSION,
            epoch: self.epoch,
            profile_id: self.profile_id.clone(),
            request_id,
            token_id: resolved.token_id,
            env_root: effective_env_root,
            consensus_policy: effective_consensus,
            receipt_digest: output.receipt_digest,
            replayed_from_idempotency: false,
        };

        if let Some(ref key) = request.idempotency_key {
            self.idempotency_cache
                .entry((token_id, key.clone()))
                .or_insert_with(|| CachedReply {
                    request_fingerprint: req_fp,
                    response: response.clone(),
                    provenance: provenance.clone(),
                    payload_digest: output.receipt_digest.unwrap_or([0u8; 32]),
                    payload_text: Some(output.payload.clone()),
                });
        }

        Ok(RobotToolResult {
            response,
            provenance,
            payload: output.payload,
        })
    }

    /// Authorize and dispatch an explicit write-to-file MCP tool call.
    ///
    /// Requires ALL FIVE guards:
    /// 1. Server-level `allow_write_tools == true` (default `false`);
    /// 2. Verified capability token with `allow_write_tools == true`;
    /// 3. `current_env_root == request.precondition_env_root` and permitted by token;
    /// 4. Non-empty `idempotency_key` (duplicate key with same fingerprint replays
    ///    without re-running `handler`; duplicate key with different fingerprint fails);
    /// 5. Budget within capability envelope and handler resources within budget.
    pub fn dispatch_write_tool<F>(
        &mut self,
        token: &CapabilityToken,
        request: &WriteToolRequest,
        current_env_root: [u8; 32],
        handler: F,
    ) -> Result<RobotToolResult<[u8; 32]>, McpError>
    where
        F: FnOnce(&ResolvedCapability) -> Result<HandlerOutput<[u8; 32]>, McpError>,
    {
        if !self.allow_write_tools {
            return Err(McpError::WriteToolsDisabled);
        }
        let resolved = token.verify_and_resolve(&self.secret, self.epoch)?;
        if !resolved.scope.allow_write_tools {
            return Err(McpError::Unauthorized(
                "capability token does not permit write-to-file tools".to_owned(),
            ));
        }
        if request.idempotency_key.trim().is_empty() {
            return Err(McpError::PreconditionFailed(
                "write-to-file tool requires a non-empty idempotency_key".to_owned(),
            ));
        }
        if !resolved.permits_env_root(&request.precondition_env_root) {
            return Err(McpError::Unauthorized(
                "precondition environment root outside capability scope".to_owned(),
            ));
        }
        if !resolved.permits_budget(request.budget) {
            return Err(McpError::Unauthorized(
                "write tool budget exceeds capability envelope".to_owned(),
            ));
        }

        // Check per-tenant idempotency cache BEFORE comparing against `current_env_root`
        // so a genuine network retry after the write already advanced the environment
        // root replays cleanly instead of falsely failing PreconditionFailed.
        let req_fp = fingerprint_write_request(request);
        let cache_key = (resolved.token_id.clone(), request.idempotency_key.clone());
        if let Some(prev) = self.idempotency_cache.get(&cache_key) {
            if !ct_eq_32(&prev.request_fingerprint, &req_fp) {
                return Err(McpError::PreconditionFailed(format!(
                    "write idempotency key `{}` reused with mismatched action",
                    request.idempotency_key
                )));
            }
            let mut prov = prev.provenance.clone();
            prov.replayed_from_idempotency = true;
            return Ok(RobotToolResult {
                response: prev.response.clone(),
                provenance: prov,
                payload: prev.payload_digest,
            });
        }

        if current_env_root != request.precondition_env_root {
            return Err(McpError::PreconditionFailed(
                "write precondition_env_root does not match current environment root".to_owned(),
            ));
        }

        let output = handler(&resolved)?;
        check_resources_within_budget(output.resources, request.budget)?;

        let effective_env_root = match output.resulting_env_root {
            Some(next_root) => {
                if !resolved.permits_env_root(&next_root) {
                    return Err(McpError::Unauthorized(
                        "resulting environment root outside capability scope".to_owned(),
                    ));
                }
                next_root
            }
            None => current_env_root,
        };

        let grade = if output.receipt_digest.is_some() {
            DataGrade::Verified
        } else {
            DataGrade::Provisional
        };
        let request_id = self.next_request_id;
        self.next_request_id = self.next_request_id.saturating_add(1);

        let response = ToolResponse {
            tool: McpTool::ApplyTactic,
            grade,
            snapshot_id: output.resulting_snapshot_id,
            resources: output.resources,
        };
        let provenance = ToolProvenance {
            schema_version: SNAPSHOT_CODEC_VERSION,
            epoch: self.epoch,
            profile_id: self.profile_id.clone(),
            request_id,
            token_id: resolved.token_id,
            env_root: effective_env_root,
            consensus_policy: resolved.scope.min_consensus,
            receipt_digest: output.receipt_digest,
            replayed_from_idempotency: false,
        };

        self.idempotency_cache.insert(
            cache_key,
            CachedReply {
                request_fingerprint: req_fp,
                response: response.clone(),
                provenance: provenance.clone(),
                payload_digest: output.payload,
                payload_text: None,
            },
        );

        Ok(RobotToolResult {
            response,
            provenance,
            payload: output.payload,
        })
    }
}

fn check_resources_within_budget(used: ResourceFacts, budget: ToolBudget) -> Result<(), McpError> {
    if !budget.admits(used) {
        return Err(McpInconclusive::BudgetExceeded.into());
    }
    Ok(())
}

fn tool_tag(tool: McpTool) -> u8 {
    match tool {
        McpTool::GoalState => 0,
        McpTool::ApplyTactic => 1,
        McpTool::SearchLemmas => 2,
        McpTool::CheckTerm => 3,
        McpTool::Eval => 4,
        McpTool::GetCertificate => 5,
        McpTool::LedgerQuery => 6,
        McpTool::TraceQuery => 7,
    }
}

fn encode_base_scope(token_id: &str, scope: &CapabilityScope) -> Vec<u8> {
    let mut out = Vec::new();
    out.extend_from_slice(b"fln.mcp.cap-base/1");
    write_str(&mut out, token_id);
    match &scope.allowed_env_roots {
        None => out.push(0),
        Some(roots) => {
            out.push(1);
            out.extend_from_slice(&(roots.len() as u64).to_le_bytes());
            for r in roots {
                out.extend_from_slice(r);
            }
        }
    }
    out.extend_from_slice(&scope.max_budget.wall_ms.to_le_bytes());
    out.extend_from_slice(&scope.max_budget.memory_bytes.to_le_bytes());
    out.extend_from_slice(&scope.max_budget.heartbeats.to_le_bytes());
    out.extend_from_slice(&scope.max_expanded_weight.to_le_bytes());
    out.extend_from_slice(&(scope.allowed_tools.len() as u64).to_le_bytes());
    for &t in &scope.allowed_tools {
        out.push(tool_tag(t));
    }
    out.push(u8::from(scope.allow_write_tools));
    out.push(scope.min_consensus.tag());
    out
}

fn encode_caveat(caveat: &Caveat) -> Vec<u8> {
    let mut out = Vec::new();
    out.extend_from_slice(b"fln.mcp.cap-caveat/1");
    match caveat {
        Caveat::RestrictEnvRoots(roots) => {
            out.push(0);
            out.extend_from_slice(&(roots.len() as u64).to_le_bytes());
            for r in roots {
                out.extend_from_slice(r);
            }
        }
        Caveat::RestrictBudget(b) => {
            out.push(1);
            out.extend_from_slice(&b.wall_ms.to_le_bytes());
            out.extend_from_slice(&b.memory_bytes.to_le_bytes());
            out.extend_from_slice(&b.heartbeats.to_le_bytes());
        }
        Caveat::RestrictExpandedWeight(w) => {
            out.push(2);
            out.extend_from_slice(&w.to_le_bytes());
        }
        Caveat::RestrictTools(tools) => {
            out.push(3);
            out.extend_from_slice(&(tools.len() as u64).to_le_bytes());
            for &t in tools {
                out.push(tool_tag(t));
            }
        }
        Caveat::DenyWriteTools => {
            out.push(4);
        }
        Caveat::RequireMinConsensus(policy) => {
            out.push(5);
            out.push(policy.tag());
        }
        Caveat::ExpiresAtEpoch(ep) => {
            out.push(6);
            out.extend_from_slice(&ep.to_le_bytes());
        }
    }
    out
}

fn fingerprint_tool_request(
    req: &ToolRequest,
    env_root: &[u8; 32],
    consensus: ConsensusPolicy,
) -> [u8; 32] {
    let mut out = Vec::new();
    out.extend_from_slice(b"fln.mcp.tool-req/1");
    out.push(tool_tag(req.tool));
    out.extend_from_slice(env_root);
    out.push(consensus.tag());
    out.extend_from_slice(&req.budget.wall_ms.to_le_bytes());
    out.extend_from_slice(&req.budget.memory_bytes.to_le_bytes());
    out.extend_from_slice(&req.budget.heartbeats.to_le_bytes());
    match req.snapshot_id {
        Some(id) => {
            out.push(1);
            out.extend_from_slice(&id.to_le_bytes());
        }
        None => out.push(0),
    }
    sha256(&out)
}

fn fingerprint_tool_request_with_args(
    req: &ToolRequest,
    env_root: &[u8; 32],
    args_digest: &[u8; 32],
    consensus: ConsensusPolicy,
) -> [u8; 32] {
    let base = fingerprint_tool_request(req, env_root, consensus);
    let mut out = Vec::with_capacity(80);
    out.extend_from_slice(b"fln.mcp.tool-req-args/1");
    out.extend_from_slice(&base);
    out.extend_from_slice(args_digest);
    sha256(&out)
}

fn fingerprint_write_request(req: &WriteToolRequest) -> [u8; 32] {
    let mut out = Vec::new();
    out.extend_from_slice(b"fln.mcp.write-req/1");
    out.extend_from_slice(&req.precondition_env_root);
    match &req.action {
        WriteToolAction::ApplyFilePatch {
            relative_path,
            patch_digest,
        } => {
            out.push(0);
            write_str(&mut out, relative_path);
            out.extend_from_slice(patch_digest);
        }
        WriteToolAction::WriteArtifact {
            artifact_key,
            content_digest,
        } => {
            out.push(1);
            write_str(&mut out, artifact_key);
            out.extend_from_slice(content_digest);
        }
    }
    sha256(&out)
}
