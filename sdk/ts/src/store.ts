import { decodeNativeError } from "./errors.ts";
import { loadNativeAddon, type NativeStoreHandle } from "./native.ts";
import type {
  AttachLcodeInput,
  AttachLcodeResult,
  BackupResult,
  ChangesOptions,
  ChangesResult,
  ConsolidateOptions,
  DetachLcodeResult,
  EvidenceReadOptions,
  FactInput,
  ForgetSummaryResult,
  InterpretInput,
  InterpretResult,
  JsonValue,
  LearnRecallInput,
  LeaseAcquireInput,
  LeaseAcquireResult,
  LeaseDropInput,
  LeaseDropResult,
  LeaseReleaseInput,
  LeaseReleaseResult,
  LeaseRenewInput,
  LeaseRenewResult,
  LeaseStatusOptions,
  LeaseStatusResult,
  LookupResult,
  MergeInput,
  MergeResult,
  ModelAdvanceBatchInput,
  ModelAdvanceInput,
  ModelCreateInput,
  ModelListOptions,
  ModelListResult,
  NapResult,
  NoteInput,
  OpenStoreOptions,
  ProfileView,
  ReadFactResult,
  ReadTaskSourceInput,
  ReadTaskSourceResult,
  RecallOptions,
  RecallResult,
  RecordReadInput,
  RecordTaskCheckInput,
  RedactResult,
  RefreshPolicyOptions,
  RefreshSnapshotResult,
  RestoreBackupInput,
  ReviseResult,
  StatsResult,
  StoredEvent,
  TaskStatusInput,
  TheoryCatalog,
  TheoryRunInput,
  UsageReport,
  VerifyClaim,
  VerifyResult,
  WakeOptions,
  WakeResult,
  WorkspaceNamespaceResult,
  WriteReceipt,
  ZoomResult,
} from "./types.ts";

function compact<T extends Record<string, unknown>>(obj: T): Record<string, unknown> {
  const out: Record<string, unknown> = {};
  for (const [k, v] of Object.entries(obj)) {
    if (v !== undefined) out[k] = v;
  }
  return out;
}

async function runStatic<T>(
  op: string,
  params: Record<string, unknown>,
  nativePath?: string,
): Promise<T> {
  const addon = loadNativeAddon(nativePath);
  try {
    const raw = await addon.callStatic(op, JSON.stringify(compact(params)));
    return JSON.parse(raw) as T;
  } catch (err) {
    throw decodeNativeError(err);
  }
}

/**
 * In-process handle to a TaskMem store backed by the native Rust library via Node-API.
 *
 * All I/O runs on the libuv worker pool so the JavaScript event loop stays responsive.
 * Supports explicit `close()` as well as `await using store = await openStore(...)`.
 */
export class TaskMemStore implements AsyncDisposable {
  readonly #handle: NativeStoreHandle;

  /** @internal */
  constructor(handle: NativeStoreHandle) {
    this.#handle = handle;
  }

  get namespace(): string {
    return this.#handle.namespace;
  }

  get profileOwner(): string {
    return this.#handle.profileOwner;
  }

  get dbPath(): string | null {
    return this.#handle.dbPath;
  }

  get isClosed(): boolean {
    return this.#handle.isClosed;
  }

  async #call<T>(op: string, params: Record<string, unknown> = {}): Promise<T> {
    try {
      const raw = await this.#handle.call(op, JSON.stringify(compact(params)));
      return JSON.parse(raw) as T;
    } catch (err) {
      throw decodeNativeError(err);
    }
  }

  async close(): Promise<void> {
    try {
      await this.#handle.close();
    } catch (err) {
      throw decodeNativeError(err);
    }
  }

  async [Symbol.asyncDispose](): Promise<void> {
    await this.close();
  }

  // ---------------------------------------------------------------------------
  // Core evidence memory

  wake(options: WakeOptions = {}): Promise<WakeResult> {
    return this.#call<WakeResult>("wake", {
      budget_chars: options.budgetChars,
      query: options.query,
      repository: options.repository,
      demand_decay: options.demandDecay,
      demand_context: options.demandContext,
      thread_id: options.threadId,
    });
  }

  recall(options: RecallOptions): Promise<RecallResult> {
    return this.#call<RecallResult>("recall", {
      query: options.query,
      limit: options.limit,
      budget_chars: options.budgetChars,
      mode: options.mode,
      include_superseded: options.includeSuperseded,
      demand_decay: options.demandDecay,
      demand_context: options.demandContext,
      thread_id: options.threadId,
    });
  }

  note(input: NoteInput): Promise<WriteReceipt> {
    return this.#call<WriteReceipt>("note", {
      text: input.text,
      kind: input.kind,
      key: input.key,
      source: input.source,
      tags: input.tags,
      pin: input.pin,
      event_time: input.eventTime,
      idempotency_key: input.idempotencyKey,
      expected_seq: input.expectedSeq,
      expected_revision: input.expectedRevision,
      if_absent: input.ifAbsent,
    });
  }

  fact(input: FactInput): Promise<WriteReceipt> {
    return this.#call<WriteReceipt>("fact", {
      key: input.key,
      text: input.text,
      source: input.source,
      tags: input.tags,
      pin: input.pin,
      event_time: input.eventTime,
      idempotency_key: input.idempotencyKey,
      expected_seq: input.expectedSeq,
      expected_revision: input.expectedRevision,
      if_absent: input.ifAbsent,
    });
  }

  readFact(key: string, options: { readonly budgetChars?: number } = {}): Promise<ReadFactResult> {
    return this.#call<ReadFactResult>("read_fact", {
      key,
      budget_chars: options.budgetChars,
    });
  }

  lookup(keys: readonly string[], options: EvidenceReadOptions = {}): Promise<LookupResult> {
    return this.#call<LookupResult>("lookup", {
      keys,
      max_reads: options.maxReads,
      revision: options.revision,
    });
  }

  verify(claims: readonly VerifyClaim[], options: EvidenceReadOptions = {}): Promise<VerifyResult> {
    return this.#call<VerifyResult>("verify", {
      claims,
      max_reads: options.maxReads,
      revision: options.revision,
    });
  }

  zoom(lo: number, hi?: number): Promise<ZoomResult> {
    return this.#call<ZoomResult>("zoom", { lo, hi });
  }

  stats(): Promise<StatsResult> {
    return this.#call<StatsResult>("stats");
  }

  usage(): Promise<UsageReport> {
    return this.#call<UsageReport>("usage");
  }

  async recordRead(input: RecordReadInput): Promise<void> {
    await this.#call<{ readonly recorded: boolean }>("record_read", {
      tool: input.tool,
      returned: input.returned,
      repository: input.repository,
    });
  }

  export(): Promise<readonly StoredEvent[]> {
    return this.#call<readonly StoredEvent[]>("export");
  }

  // ---------------------------------------------------------------------------
  // Source mutations & maintenance

  revise(seq: number, text: string): Promise<ReviseResult> {
    return this.#call<ReviseResult>("revise", { seq, text });
  }

  redact(seq: number): Promise<RedactResult> {
    return this.#call<RedactResult>("redact", { seq });
  }

  scrub(): Promise<Record<string, unknown>> {
    return this.#call<Record<string, unknown>>("scrub");
  }

  nap(limit = 1): Promise<NapResult> {
    return this.#call<NapResult>("nap", { limit });
  }

  merge(input: MergeInput): Promise<MergeResult> {
    return this.#call<MergeResult>("merge", {
      lo: input.lo,
      hi: input.hi,
      summary: input.summary,
      expected_digest: input.expectedDigest,
    });
  }

  forgetSummary(lo: number, hi: number): Promise<ForgetSummaryResult> {
    return this.#call<ForgetSummaryResult>("forget_summary", { lo, hi });
  }

  consolidate(options: ConsolidateOptions = {}): Promise<Record<string, unknown>> {
    return this.#call<Record<string, unknown>>("consolidate", {
      k: options.k,
      seed: options.seed,
      epochs: options.epochs,
    });
  }

  async metricRefreshDue(policy: RefreshPolicyOptions = {}): Promise<boolean> {
    const res = await this.#call<{ readonly due: boolean }>("metric_refresh_due", {
      max_pending_changes: policy.maxPendingChanges,
      max_dirty_seconds: policy.maxDirtySeconds,
    });
    return res.due;
  }

  refreshMetricSnapshot(policy: RefreshPolicyOptions = {}): Promise<RefreshSnapshotResult> {
    return this.#call<RefreshSnapshotResult>("refresh_metric_snapshot", {
      max_pending_changes: policy.maxPendingChanges,
      max_dirty_seconds: policy.maxDirtySeconds,
    });
  }

  gcSidecars(namespace?: string): Promise<Record<string, unknown>> {
    return this.#call<Record<string, unknown>>("gc_sidecars", { namespace });
  }

  purgeNamespace(namespace?: string): Promise<Record<string, unknown>> {
    return this.#call<Record<string, unknown>>("purge_namespace", { namespace });
  }

  compactVectors(vacuum = false): Promise<Record<string, unknown>> {
    return this.#call<Record<string, unknown>>("compact_vectors", { vacuum });
  }

  learnRecall(input: LearnRecallInput): Promise<Record<string, unknown>> {
    return this.#call<Record<string, unknown>>("learn_recall", {
      query: input.query,
      relevant_seq: input.relevantSeq,
      observation_id: input.observationId,
      limit: input.limit,
      budget_chars: input.budgetChars,
      include_superseded: input.includeSuperseded,
      demand_decay: input.demandDecay,
      demand_context: input.demandContext,
    });
  }

  // ---------------------------------------------------------------------------
  // Live coordination: change cursor & fenced leases

  changes(options: ChangesOptions = {}): Promise<ChangesResult> {
    return this.#call<ChangesResult>("changes", {
      since_seq: options.sinceSeq,
      kinds: options.kinds,
      keys: options.keys,
      limit: options.limit,
      pointers_only: options.pointersOnly,
    });
  }

  leaseAcquire(input: LeaseAcquireInput): Promise<LeaseAcquireResult> {
    return this.#call<LeaseAcquireResult>("lease_acquire", {
      scope: input.scope,
      holder: input.holder,
      ttl_secs: input.ttlSecs,
      metadata: input.metadata,
    });
  }

  leaseRenew(input: LeaseRenewInput): Promise<LeaseRenewResult> {
    return this.#call<LeaseRenewResult>("lease_renew", {
      scope: input.scope,
      holder: input.holder,
      epoch: input.epoch,
      ttl_secs: input.ttlSecs,
    });
  }

  leaseRelease(input: LeaseReleaseInput): Promise<LeaseReleaseResult> {
    return this.#call<LeaseReleaseResult>("lease_release", {
      scope: input.scope,
      holder: input.holder,
      epoch: input.epoch,
    });
  }

  leaseStatus(options: LeaseStatusOptions = {}): Promise<LeaseStatusResult> {
    return this.#call<LeaseStatusResult>("lease_status", {
      scope: options.scope,
      holder: options.holder,
      include_expired: options.includeExpired,
    });
  }

  leaseDrop(input: LeaseDropInput): Promise<LeaseDropResult> {
    return this.#call<LeaseDropResult>("lease_drop", {
      holder: input.holder,
      handoff: input.handoff,
      actor: input.actor,
      session: input.session,
      source: input.source,
      idempotency_key: input.idempotencyKey,
    });
  }

  // ---------------------------------------------------------------------------
  // Executable finite models

  modelList(options: ModelListOptions = {}): Promise<ModelListResult> {
    return this.#call<ModelListResult>("model_list", {
      limit: options.limit,
      after: options.after,
    });
  }

  modelCreate(input: ModelCreateInput): Promise<Record<string, unknown>> {
    return this.#call<Record<string, unknown>>("model_create", {
      name: input.name,
      family: input.family,
      specification: input.specification,
    });
  }

  modelRead(name: string, query?: JsonValue): Promise<Record<string, unknown>> {
    return this.#call<Record<string, unknown>>("model_read", {
      name,
      query,
    });
  }

  modelAdvance(input: ModelAdvanceInput): Promise<Record<string, unknown>> {
    return this.#call<Record<string, unknown>>("model_advance", {
      name: input.name,
      expected_version: input.expectedVersion,
      event: input.event,
    });
  }

  modelAdvanceBatch(input: ModelAdvanceBatchInput): Promise<Record<string, unknown>> {
    return this.#call<Record<string, unknown>>("model_advance_batch", {
      name: input.name,
      expected_version: input.expectedVersion,
      events: input.events,
    });
  }

  // ---------------------------------------------------------------------------
  // Scoped user profiles

  profile(repository: string): Promise<ProfileView> {
    return this.#call<ProfileView>("profile", { repository });
  }

  interpret(input: InterpretInput): Promise<InterpretResult> {
    return this.#call<InterpretResult>("interpret", {
      repository: input.repository,
      conversation: input.conversation,
      turn_id: input.turnId,
      text: input.text,
      source: input.source,
      known: input.known,
      change: input.change,
      styles: input.styles,
      checks: input.checks,
      ignore_unrecognized: input.ignoreUnrecognized,
    });
  }

  // ---------------------------------------------------------------------------
  // Attached lcode threads

  attachLcode(input: AttachLcodeInput): Promise<AttachLcodeResult> {
    return this.#call<AttachLcodeResult>("attach_lcode", {
      workspace: input.workspace,
      thread_id: input.threadId,
      granularity: input.granularity,
      lcode_program: input.lcodeProgram,
      max_bytes: input.maxBytes,
    });
  }

  detachLcode(threadId: string): Promise<DetachLcodeResult> {
    return this.#call<DetachLcodeResult>("detach_lcode", { thread_id: threadId });
  }

  async attachedThreads(): Promise<readonly string[]> {
    const res = await this.#call<{ readonly threads: readonly string[] }>("attached_threads");
    return res.threads;
  }

  taskStatus(input: TaskStatusInput): Promise<Record<string, unknown>> {
    return this.#call<Record<string, unknown>>("task_status", {
      thread_id: input.threadId,
      query: input.query,
      limit: input.limit,
      budget_chars: input.budgetChars,
      lcode_program: input.lcodeProgram,
      max_bytes: input.maxBytes,
    });
  }

  readTaskSource(input: ReadTaskSourceInput): Promise<ReadTaskSourceResult> {
    return this.#call<ReadTaskSourceResult>("read_task_source", {
      thread_id: input.threadId,
      item_id: input.itemId,
      offset: input.offset,
      budget_chars: input.budgetChars,
      lcode_program: input.lcodeProgram,
      max_bytes: input.maxBytes,
    });
  }

  recordTaskCheck(input: RecordTaskCheckInput): Promise<Record<string, unknown>> {
    return this.#call<Record<string, unknown>>("record_task_check", {
      thread_id: input.threadId,
      item_id: input.itemId,
      progress: input.progress,
      blocker: input.blocker,
      next_check: input.nextCheck,
      lcode_program: input.lcodeProgram,
      max_bytes: input.maxBytes,
    });
  }

  // ---------------------------------------------------------------------------
  // Backups & checksummed logical archives

  backup(destDir: string): Promise<BackupResult> {
    return this.#call<BackupResult>("backup", { dest_dir: destDir });
  }

  exportArchive(archivePath: string): Promise<Record<string, unknown>> {
    return this.#call<Record<string, unknown>>("export_archive", { path: archivePath });
  }

  importArchive(archivePath: string): Promise<Record<string, unknown>> {
    return this.#call<Record<string, unknown>>("import_archive", { path: archivePath });
  }
}

export async function openStore(options: OpenStoreOptions = {}): Promise<TaskMemStore> {
  const addon = loadNativeAddon(options.nativePath);
  const payload = compact({
    db_path: options.dbPath,
    namespace: options.namespace,
    profile_owner: options.profileOwner,
    mode: options.mode,
    register_promotion: options.registerPromotion,
  });
  try {
    const handle = await addon.openStore(JSON.stringify(payload));
    return new TaskMemStore(handle);
  } catch (err) {
    throw decodeNativeError(err);
  }
}

export function openMemoryStore(
  namespace = "default",
  options: Omit<OpenStoreOptions, "dbPath" | "namespace" | "mode"> = {},
): Promise<TaskMemStore> {
  return openStore({ ...options, dbPath: ":memory:", namespace, mode: "inMemory" });
}

export function theoryCatalog(nativePath?: string): Promise<TheoryCatalog> {
  return runStatic<TheoryCatalog>("theory_catalog", {}, nativePath);
}

export function theoryRun(
  input: TheoryRunInput,
  nativePath?: string,
): Promise<Record<string, unknown>> {
  return runStatic<Record<string, unknown>>(
    "theory_run",
    {
      family: input.family,
      operation: input.operation,
      arguments: input.arguments,
    },
    nativePath,
  );
}

export function backupDatabase(
  dbPath: string,
  destDir: string,
  nativePath?: string,
): Promise<BackupResult> {
  return runStatic<BackupResult>("backup", { db_path: dbPath, dest_dir: destDir }, nativePath);
}

export function restoreBackup(
  input: RestoreBackupInput,
  nativePath?: string,
): Promise<Record<string, unknown>> {
  return runStatic<Record<string, unknown>>(
    "restore",
    {
      backup_dir: input.backupDir,
      dest_dir: input.destDir,
      manifest_sha256: input.manifestSha256,
    },
    nativePath,
  );
}

export async function gitRoot(dirPath: string, nativePath?: string): Promise<string | null> {
  const res = await runStatic<{ readonly root: string | null }>(
    "git_root",
    { path: dirPath },
    nativePath,
  );
  return res.root;
}

export function namespaceForRoot(rootPath: string, nativePath?: string): string {
  const addon = loadNativeAddon(nativePath);
  try {
    return addon.namespaceForRootSync(rootPath);
  } catch (err) {
    throw decodeNativeError(err);
  }
}

export function resolveWorkspaceNamespace(
  dirPath: string,
  options: { readonly allowTmp?: boolean; readonly nativePath?: string } = {},
): Promise<WorkspaceNamespaceResult> {
  return runStatic<WorkspaceNamespaceResult>(
    "workspace_namespace",
    { path: dirPath, allow_tmp: options.allowTmp },
    options.nativePath,
  );
}

export function nativeVersion(nativePath?: string): string {
  const addon = loadNativeAddon(nativePath);
  return addon.version();
}
