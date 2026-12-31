/**
 * Complete TypeScript type definitions covering TaskMem's core memory, multiscale summaries,
 * live coordination, finite models, scoped profiles, attached threads, and admin/embed helpers.
 */

export type EventKind = "note" | "decision" | "observation" | "error" | "procedure" | "fact";
export type OpenMode = "readWriteCreate" | "readWriteExisting" | "readOnly" | "inMemory";
export type RegisterPromotionMode = "auto" | "off";
export type RecallMode =
  | "auto"
  | "hybrid"
  | "lexical"
  | "metric"
  | "bm25"
  | "messages"
  | "passages"
  | "timeline";
export type DemandContext = "unconditional" | "previous_source";
export type ProfileSource = "direct" | "reported";
export type AttachedGranularity = "messages" | "passages";
export type McpToolMode = "core" | "full";
export type JsonValue =
  | null
  | boolean
  | number
  | string
  | readonly JsonValue[]
  | { readonly [key: string]: JsonValue };

export interface OpenStoreOptions {
  /** SQLite path, or `":memory:"` for an ephemeral in-memory store. Defaults to `~/.taskmem/memory.sqlite3`. */
  readonly dbPath?: string;
  /** Namespace scope. Defaults to `"default"`. */
  readonly namespace?: string;
  /** Shared user profile owner. Defaults to `namespace`. */
  readonly profileOwner?: string;
  /** File open mode. Defaults to `"readWriteCreate"`. */
  readonly mode?: OpenMode;
  /** Register arena promotion mode. Defaults to `"auto"`. */
  readonly registerPromotion?: RegisterPromotionMode;
  /** Explicit override path to the compiled `.node` native addon. */
  readonly nativePath?: string;
}

export interface FactPreconditions {
  readonly ifAbsent?: boolean;
  readonly expectedSeq?: number;
  readonly expectedRevision?: number;
}

export interface NoteInput extends FactPreconditions {
  readonly text: string;
  readonly kind?: EventKind;
  readonly key?: string;
  readonly source?: string;
  readonly tags?: readonly string[];
  readonly pin?: boolean;
  /** Unix timestamp in seconds. */
  readonly eventTime?: number;
  readonly idempotencyKey?: string;
}

export interface FactInput extends FactPreconditions {
  readonly key: string;
  readonly text: string;
  readonly source?: string;
  readonly tags?: readonly string[];
  readonly pin?: boolean;
  /** Unix timestamp in seconds. */
  readonly eventTime?: number;
  readonly idempotencyKey?: string;
}

export interface StoredEvent {
  readonly id: number;
  readonly seq: number;
  readonly text: string;
  readonly kind: string;
  readonly key: string | null;
  readonly source: string | null;
  readonly tags: readonly string[];
  readonly pin: boolean;
  readonly event_time: number;
  readonly created_at: number;
  readonly supersedes: number | null;
  readonly active: boolean;
}

export interface WriteReceipt {
  readonly id: number;
  readonly seq: number;
  readonly event: StoredEvent;
  readonly duplicate: boolean;
  readonly merge_due: boolean;
}

export interface WakeOptions {
  readonly budgetChars?: number;
  readonly query?: string;
  readonly repository?: string;
  readonly demandDecay?: string;
  readonly demandContext?: DemandContext;
  readonly threadId?: string;
}

export interface WakeSourceItem {
  readonly type?: "source";
  readonly id: number;
  readonly seq: number;
  readonly lo?: number;
  readonly hi?: number;
  readonly text: string;
  readonly kind: string;
  readonly key: string | null;
  readonly active: boolean;
  readonly score?: number;
  readonly excerpt_truncated?: boolean;
  readonly [key: string]: unknown;
}

export interface WakeSummaryItem {
  readonly type: "summary";
  readonly lo: number;
  readonly hi: number;
  readonly text: string;
  readonly approximate: boolean;
  readonly excerpt_truncated?: boolean;
}

export type WakeItem = WakeSourceItem | WakeSummaryItem;

export interface WakeResult {
  readonly namespace: string;
  readonly text: string;
  readonly chars: number;
  readonly budget_chars: number;
  readonly items: readonly WakeItem[];
  readonly truncated: boolean;
  readonly source_count: number;
  readonly guidance?: string;
  readonly budget_warning?: string;
  readonly thread_warning?: string;
  readonly profile?: ProfileView;
  readonly query_selection?: Record<string, unknown>;
  readonly allocation?: Record<string, unknown>;
  readonly available_models?: ModelListResult;
}

export interface RecallOptions {
  readonly query: string;
  readonly limit?: number;
  readonly budgetChars?: number;
  readonly mode?: RecallMode;
  readonly includeSuperseded?: boolean;
  readonly demandDecay?: string;
  readonly demandContext?: DemandContext;
  readonly threadId?: string;
}

export interface RecallResult {
  readonly text: string;
  readonly chars: number;
  readonly budget_chars: number;
  readonly matches: readonly WakeSourceItem[];
  readonly truncated: boolean;
  readonly thread_warning?: string;
  readonly retrieval?: Record<string, unknown>;
}

export interface ReadFactResult {
  readonly namespace: string;
  readonly key: string;
  readonly budget_chars: number;
  readonly scope: string;
  readonly chars: number;
  readonly status: "present" | "absent" | "abstain";
  readonly text?: string;
  readonly source?: string | null;
  readonly required_chars?: number;
  readonly witness?: {
    readonly seq: number;
    readonly request_hash: string;
  };
}

export interface EvidenceReadOptions {
  readonly maxReads?: number;
  readonly revision?: number;
}

export interface EvidenceContract {
  readonly name: string;
  readonly revision_semantics: string;
  readonly scope: string;
  readonly semantics: string;
}

export interface LookupResult {
  readonly contract: EvidenceContract;
  readonly namespace: string;
  readonly revision: number;
  readonly latest_revision: number;
  readonly source_seq_limit: number;
  readonly max_reads: number;
  readonly reads_used: number;
  readonly status: string;
  readonly reason: string;
  readonly read_model: string;
  readonly answer: Readonly<Record<string, string | null>>;
  readonly unresolved_keys: readonly string[];
  readonly evidence: readonly Record<string, unknown>[];
  readonly [key: string]: unknown;
}

export type VerifyClaim =
  | { readonly key: string; readonly equals: string }
  | { readonly key: string; readonly exists: boolean };

export interface VerifyResult {
  readonly contract: EvidenceContract;
  readonly namespace: string;
  readonly revision: number;
  readonly latest_revision: number;
  readonly source_seq_limit: number;
  readonly max_reads: number;
  readonly reads_used: number;
  readonly status: string;
  readonly reason: string;
  readonly read_model: string;
  readonly answer: boolean | null;
  readonly checks: readonly Record<string, unknown>[];
  readonly unchecked_claim_indices: readonly number[];
  readonly unresolved_keys: readonly string[];
  readonly evidence: readonly Record<string, unknown>[];
  readonly [key: string]: unknown;
}

export interface ZoomResult {
  readonly lo: number;
  readonly hi: number;
  readonly leaf: boolean;
  readonly items: readonly Record<string, unknown>[];
}

export interface StatsResult {
  readonly namespace: string;
  readonly schema_version: number;
  readonly source_count: number;
  readonly source_revision: number;
  readonly state_version: number;
  readonly active_facts: number;
  readonly auto_sources: number;
  readonly summaries: number;
  readonly counts_by_kind: Readonly<Record<string, number>>;
  readonly fts5: boolean;
  readonly feature_space: string;
  readonly index_status: string;
  readonly index_bytes: number;
  readonly sidecar_bytes: number;
  readonly database_and_wal_bytes: number;
  readonly last_write_at: number | null;
  readonly reads: Record<string, unknown>;
  readonly limits: readonly string[];
}

export interface UsageNamespaceEntry {
  readonly namespace: string;
  readonly repository: string | null;
  readonly sources: number;
  readonly auto_sources: number;
  readonly last_write_at: number | null;
  readonly reads: {
    readonly total: number;
    readonly with_results: number;
    readonly empty: number;
    readonly last_read_at: number | null;
  };
}

export interface UsageReport {
  readonly counted: string;
  readonly namespaces: readonly UsageNamespaceEntry[];
}

export interface RecordReadInput {
  readonly tool: string;
  readonly returned: number;
  readonly repository?: string;
}

export interface ReviseResult {
  readonly id: number;
  readonly seq: number;
  readonly changed: boolean;
  readonly event: StoredEvent;
  readonly index_invalidated: boolean;
  readonly merge_due: boolean;
  readonly summaries_invalidated: number;
  readonly storage_scrub: Record<string, unknown>;
  readonly [key: string]: unknown;
}

export interface RedactResult {
  readonly id: number;
  readonly seq: number;
  readonly changed: boolean;
  readonly redacted: boolean;
  readonly was_current_fact: boolean;
  readonly index_invalidated: boolean;
  readonly merge_due: boolean;
  readonly summaries_invalidated: number;
  readonly storage_scrub: Record<string, unknown>;
  readonly [key: string]: unknown;
}

export interface NapTask {
  readonly lo: number;
  readonly hi: number;
  readonly expected_digest: string;
  readonly children: readonly Record<string, unknown>[];
  readonly instruction: string;
}

export interface NapResult {
  readonly pending: boolean;
  readonly tasks: readonly NapTask[];
}

export interface MergeInput {
  readonly lo: number;
  readonly hi: number;
  readonly summary: string;
  readonly expectedDigest?: string;
}

export interface MergeResult {
  readonly lo: number;
  readonly hi: number;
  readonly summary: string;
  readonly source_digest: string;
}

export interface ForgetSummaryResult {
  readonly lo: number;
  readonly hi: number;
  readonly removed: number;
  readonly source_records_deleted: number;
}

export interface ConsolidateOptions {
  readonly k?: number;
  readonly seed?: number;
  readonly epochs?: number;
}

export interface RefreshPolicyOptions {
  readonly maxPendingChanges?: number;
  readonly maxDirtySeconds?: number;
}

export type RefreshSnapshotResult =
  | { readonly outcome: "not_due" }
  | { readonly outcome: "read_only" }
  | { readonly outcome: "superseded" }
  | { readonly outcome: "published"; readonly source_revision: number };

export interface LearnRecallInput {
  readonly query: string;
  readonly relevantSeq: number;
  readonly observationId: string;
  readonly limit?: number;
  readonly budgetChars?: number;
  readonly includeSuperseded?: boolean;
  readonly demandDecay?: string;
  readonly demandContext?: DemandContext;
}

export interface ChangesOptions {
  readonly sinceSeq?: number;
  readonly kinds?: readonly string[];
  readonly keys?: readonly string[];
  readonly limit?: number;
  readonly pointersOnly?: boolean;
}

export interface ChangePointer {
  readonly id: number;
  readonly seq: number;
  readonly kind: string;
  readonly key: string | null;
  readonly active: boolean;
}

export interface ChangeOccurrence {
  readonly event_id: string;
  readonly name: string;
  readonly timestamp: string;
  readonly cursor: string;
  readonly data: StoredEvent | ChangePointer;
}

export interface ChangesResult {
  readonly namespace: string;
  readonly since_seq: number;
  readonly changes: readonly ChangeOccurrence[];
  readonly cursor: string;
  readonly next_since_seq: number;
  readonly head_seq: number;
  readonly source_revision: number;
  readonly revision: number;
  readonly state_version: number;
  readonly has_more: boolean;
  readonly truncated: boolean;
}

export interface LeaseRecord {
  readonly scope: string;
  readonly holder: string;
  readonly epoch: number;
  readonly acquired_at_ms: number;
  readonly renewed_at_ms: number;
  readonly expires_at_ms: number;
  readonly metadata: JsonValue | null;
}

export interface LeaseAcquireInput {
  readonly scope: string;
  readonly holder: string;
  readonly ttlSecs: number;
  readonly metadata?: JsonValue;
}

export interface LeaseAcquireResult {
  readonly acquired: boolean;
  readonly lease: LeaseRecord;
  readonly now_ms: number;
}

export interface LeaseRenewInput {
  readonly scope: string;
  readonly holder: string;
  readonly epoch: number;
  readonly ttlSecs: number;
}

export interface LeaseRenewResult {
  readonly renewed: boolean;
  readonly lease: LeaseRecord;
  readonly now_ms: number;
}

export interface LeaseReleaseInput {
  readonly scope: string;
  readonly holder: string;
  readonly epoch: number;
}

export interface LeaseReleaseResult {
  readonly released: boolean;
  readonly scope: string;
  readonly epoch: number;
}

export interface LeaseStatusOptions {
  readonly scope?: string;
  readonly holder?: string;
  readonly includeExpired?: boolean;
}

export interface LeaseStatusResult {
  readonly leases: readonly LeaseRecord[];
  readonly now_ms: number;
}

export interface LeaseDropInput {
  readonly holder: string;
  readonly handoff?: string;
  readonly actor?: string;
  readonly session?: string;
  readonly source?: string;
  readonly idempotencyKey?: string;
}

export interface LeaseDropResult {
  readonly holder: string;
  readonly released: readonly LeaseRecord[];
  readonly handoff: WriteReceipt | null;
}

export interface TheoryCatalog {
  readonly edition: string;
  readonly families: readonly string[];
  readonly operations: Readonly<Record<string, readonly string[]>>;
  readonly interface: string;
  readonly [key: string]: unknown;
}

export interface TheoryRunInput {
  readonly family: string;
  readonly operation: string;
  readonly arguments?: Record<string, unknown>;
}

export interface ModelListOptions {
  readonly limit?: number;
  readonly after?: string;
}

export interface ModelListEntry {
  readonly name: string;
  readonly family: string;
  readonly payload_bits: number;
  readonly version: number;
}

export interface ModelListResult {
  readonly models: readonly ModelListEntry[];
  readonly next_after: string | null;
}

export interface ModelCreateInput {
  readonly name: string;
  readonly family: "register" | "machine" | "temporal";
  readonly specification: Record<string, unknown>;
}

export interface ModelAdvanceInput {
  readonly name: string;
  readonly expectedVersion: number;
  readonly event: string | number;
}

export interface ModelAdvanceBatchInput {
  readonly name: string;
  readonly expectedVersion: number;
  readonly events: readonly (string | number)[];
}

export interface ProfileView {
  readonly repository: string;
  readonly commit: "unspecified" | "granted" | "denied";
  readonly push: "unspecified" | "granted" | "denied";
  readonly style: string | null;
  readonly review_checks: readonly string[];
  readonly [key: string]: unknown;
}

export interface InterpretInput {
  readonly repository: string;
  readonly conversation: string;
  readonly turnId: string;
  readonly text: string;
  readonly source?: ProfileSource;
  readonly known?: readonly string[];
  readonly change?: string;
  readonly styles?: readonly string[];
  readonly checks?: readonly string[];
  readonly ignoreUnrecognized?: boolean;
}

export interface InterpretResult {
  readonly duplicate: boolean;
  readonly decision: Record<string, unknown>;
  readonly profile: ProfileView;
  readonly [key: string]: unknown;
}

export interface AttachedReaderOptions {
  readonly lcodeProgram?: string;
  readonly maxBytes?: number;
}

export interface AttachLcodeInput extends AttachedReaderOptions {
  readonly workspace: string;
  readonly threadId: string;
  readonly granularity?: AttachedGranularity;
}

export interface AttachLcodeResult {
  readonly thread_id: string;
  readonly repository: string;
  readonly granularity: AttachedGranularity;
}

export interface DetachLcodeResult {
  readonly thread_id: string;
  readonly detached: boolean;
}

export interface TaskStatusInput extends AttachedReaderOptions {
  readonly threadId: string;
  readonly query?: string;
  readonly limit?: number;
  readonly budgetChars?: number;
}

export interface ReadTaskSourceInput extends AttachedReaderOptions {
  readonly threadId: string;
  readonly itemId: string;
  readonly offset?: number;
  readonly budgetChars?: number;
}

export interface ReadTaskSourceResult {
  readonly thread_id: string;
  readonly item_id: string;
  readonly ref: string;
  readonly role: string;
  readonly text: string;
  readonly source_sha256: string;
  readonly source_chars: number;
  readonly next_offset: number | null;
}

export interface RecordTaskCheckInput extends AttachedReaderOptions {
  readonly threadId: string;
  readonly itemId: string;
  readonly progress: string;
  readonly blocker?: string;
  readonly nextCheck?: string;
}

export interface BackupResult {
  readonly directory: string;
  readonly manifest_sha256: string;
  readonly [key: string]: unknown;
}

export interface RestoreBackupInput {
  readonly backupDir: string;
  readonly destDir: string;
  readonly manifestSha256: string;
}

export interface WorkspaceNamespaceResult {
  readonly root: string | null;
  readonly namespace: string | null;
}

export interface McpServeOptions {
  readonly dbPath?: string;
  readonly namespace?: string;
  readonly workspace?: string;
  readonly profileOwner?: string;
  readonly noCreate?: boolean;
  readonly registerPromotion?: RegisterPromotionMode;
  readonly tools?: McpToolMode | "core,coordination" | "full,coordination";
  readonly coordination?: boolean;
  readonly maxFrameBytes?: number;
  readonly repository?: string;
  readonly profileOnly?: boolean;
  readonly nativePath?: string;
}
