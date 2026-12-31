// Native Effect v4 entrypoint (`@lucasacoutinho/taskmem/effect`).
// Uses `Context.Service`, `Layer.effect`, and `Effect.acquireRelease` with typed `TaskMemTaggedError`.

import * as Context from "effect/Context";
import * as Effect from "effect/Effect";
import * as Layer from "effect/Layer";
import { decodeNativeError, type TaskMemTaggedError } from "../errors.ts";
import { createStorePool, type StorePoolOptions, type TaskMemPool } from "../pool.ts";
import {
  backupDatabase,
  gitRoot,
  namespaceForRoot,
  nativeVersion,
  openMemoryStore,
  openStore,
  resolveWorkspaceNamespace,
  restoreBackup,
  theoryCatalog,
  theoryRun,
  type TaskMemStore,
} from "../store.ts";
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
} from "../types.ts";

function lift<A>(thunk: () => Promise<A>): Effect.Effect<A, TaskMemTaggedError> {
  return Effect.tryPromise({
    try: thunk,
    catch: decodeNativeError,
  });
}

export interface EffectTaskMemClient {
  readonly namespace: string;
  readonly profileOwner: string;
  readonly dbPath: string | null;
  readonly isClosed: () => boolean;
  readonly close: () => Effect.Effect<void, TaskMemTaggedError>;

  readonly wake: (options?: WakeOptions) => Effect.Effect<WakeResult, TaskMemTaggedError>;
  readonly recall: (options: RecallOptions) => Effect.Effect<RecallResult, TaskMemTaggedError>;
  readonly note: (input: NoteInput) => Effect.Effect<WriteReceipt, TaskMemTaggedError>;
  readonly fact: (input: FactInput) => Effect.Effect<WriteReceipt, TaskMemTaggedError>;
  readonly readFact: (
    key: string,
    options?: { readonly budgetChars?: number },
  ) => Effect.Effect<ReadFactResult, TaskMemTaggedError>;
  readonly lookup: (
    keys: readonly string[],
    options?: EvidenceReadOptions,
  ) => Effect.Effect<LookupResult, TaskMemTaggedError>;
  readonly verify: (
    claims: readonly VerifyClaim[],
    options?: EvidenceReadOptions,
  ) => Effect.Effect<VerifyResult, TaskMemTaggedError>;
  readonly zoom: (lo: number, hi?: number) => Effect.Effect<ZoomResult, TaskMemTaggedError>;
  readonly stats: () => Effect.Effect<StatsResult, TaskMemTaggedError>;
  readonly usage: () => Effect.Effect<UsageReport, TaskMemTaggedError>;
  readonly recordRead: (input: RecordReadInput) => Effect.Effect<void, TaskMemTaggedError>;
  readonly export: () => Effect.Effect<readonly StoredEvent[], TaskMemTaggedError>;

  readonly revise: (seq: number, text: string) => Effect.Effect<ReviseResult, TaskMemTaggedError>;
  readonly redact: (seq: number) => Effect.Effect<RedactResult, TaskMemTaggedError>;
  readonly scrub: () => Effect.Effect<Record<string, unknown>, TaskMemTaggedError>;
  readonly nap: (limit?: number) => Effect.Effect<NapResult, TaskMemTaggedError>;
  readonly merge: (input: MergeInput) => Effect.Effect<MergeResult, TaskMemTaggedError>;
  readonly forgetSummary: (
    lo: number,
    hi: number,
  ) => Effect.Effect<ForgetSummaryResult, TaskMemTaggedError>;
  readonly consolidate: (
    options?: ConsolidateOptions,
  ) => Effect.Effect<Record<string, unknown>, TaskMemTaggedError>;
  readonly metricRefreshDue: (
    policy?: RefreshPolicyOptions,
  ) => Effect.Effect<boolean, TaskMemTaggedError>;
  readonly refreshMetricSnapshot: (
    policy?: RefreshPolicyOptions,
  ) => Effect.Effect<RefreshSnapshotResult, TaskMemTaggedError>;
  readonly gcSidecars: (
    namespace?: string,
  ) => Effect.Effect<Record<string, unknown>, TaskMemTaggedError>;
  readonly purgeNamespace: (
    namespace?: string,
  ) => Effect.Effect<Record<string, unknown>, TaskMemTaggedError>;
  readonly compactVectors: (
    vacuum?: boolean,
  ) => Effect.Effect<Record<string, unknown>, TaskMemTaggedError>;
  readonly learnRecall: (
    input: LearnRecallInput,
  ) => Effect.Effect<Record<string, unknown>, TaskMemTaggedError>;

  readonly changes: (options?: ChangesOptions) => Effect.Effect<ChangesResult, TaskMemTaggedError>;
  readonly leaseAcquire: (
    input: LeaseAcquireInput,
  ) => Effect.Effect<LeaseAcquireResult, TaskMemTaggedError>;
  readonly leaseRenew: (
    input: LeaseRenewInput,
  ) => Effect.Effect<LeaseRenewResult, TaskMemTaggedError>;
  readonly leaseRelease: (
    input: LeaseReleaseInput,
  ) => Effect.Effect<LeaseReleaseResult, TaskMemTaggedError>;
  readonly leaseStatus: (
    options?: LeaseStatusOptions,
  ) => Effect.Effect<LeaseStatusResult, TaskMemTaggedError>;
  readonly leaseDrop: (
    input: LeaseDropInput,
  ) => Effect.Effect<LeaseDropResult, TaskMemTaggedError>;

  readonly modelList: (
    options?: ModelListOptions,
  ) => Effect.Effect<ModelListResult, TaskMemTaggedError>;
  readonly modelCreate: (
    input: ModelCreateInput,
  ) => Effect.Effect<Record<string, unknown>, TaskMemTaggedError>;
  readonly modelRead: (
    name: string,
    query?: JsonValue,
  ) => Effect.Effect<Record<string, unknown>, TaskMemTaggedError>;
  readonly modelAdvance: (
    input: ModelAdvanceInput,
  ) => Effect.Effect<Record<string, unknown>, TaskMemTaggedError>;
  readonly modelAdvanceBatch: (
    input: ModelAdvanceBatchInput,
  ) => Effect.Effect<Record<string, unknown>, TaskMemTaggedError>;

  readonly profile: (repository: string) => Effect.Effect<ProfileView, TaskMemTaggedError>;
  readonly interpret: (
    input: InterpretInput,
  ) => Effect.Effect<InterpretResult, TaskMemTaggedError>;

  readonly attachLcode: (
    input: AttachLcodeInput,
  ) => Effect.Effect<AttachLcodeResult, TaskMemTaggedError>;
  readonly detachLcode: (threadId: string) => Effect.Effect<DetachLcodeResult, TaskMemTaggedError>;
  readonly attachedThreads: () => Effect.Effect<readonly string[], TaskMemTaggedError>;
  readonly taskStatus: (
    input: TaskStatusInput,
  ) => Effect.Effect<Record<string, unknown>, TaskMemTaggedError>;
  readonly readTaskSource: (
    input: ReadTaskSourceInput,
  ) => Effect.Effect<ReadTaskSourceResult, TaskMemTaggedError>;
  readonly recordTaskCheck: (
    input: RecordTaskCheckInput,
  ) => Effect.Effect<Record<string, unknown>, TaskMemTaggedError>;

  readonly backup: (destDir: string) => Effect.Effect<BackupResult, TaskMemTaggedError>;
  readonly exportArchive: (
    archivePath: string,
  ) => Effect.Effect<Record<string, unknown>, TaskMemTaggedError>;
  readonly importArchive: (
    archivePath: string,
  ) => Effect.Effect<Record<string, unknown>, TaskMemTaggedError>;
}

export function makeEffectTaskMemClient(store: TaskMemStore): EffectTaskMemClient {
  return {
    namespace: store.namespace,
    profileOwner: store.profileOwner,
    dbPath: store.dbPath,
    isClosed: () => store.isClosed,
    close: () => lift(() => store.close()),

    wake: (options) => lift(() => store.wake(options)),
    recall: (options) => lift(() => store.recall(options)),
    note: (input) => lift(() => store.note(input)),
    fact: (input) => lift(() => store.fact(input)),
    readFact: (key, options) => lift(() => store.readFact(key, options)),
    lookup: (keys, options) => lift(() => store.lookup(keys, options)),
    verify: (claims, options) => lift(() => store.verify(claims, options)),
    zoom: (lo, hi) => lift(() => store.zoom(lo, hi)),
    stats: () => lift(() => store.stats()),
    usage: () => lift(() => store.usage()),
    recordRead: (input) => lift(() => store.recordRead(input)),
    export: () => lift(() => store.export()),

    revise: (seq, text) => lift(() => store.revise(seq, text)),
    redact: (seq) => lift(() => store.redact(seq)),
    scrub: () => lift(() => store.scrub()),
    nap: (limit) => lift(() => store.nap(limit)),
    merge: (input) => lift(() => store.merge(input)),
    forgetSummary: (lo, hi) => lift(() => store.forgetSummary(lo, hi)),
    consolidate: (options) => lift(() => store.consolidate(options)),
    metricRefreshDue: (policy) => lift(() => store.metricRefreshDue(policy)),
    refreshMetricSnapshot: (policy) => lift(() => store.refreshMetricSnapshot(policy)),
    gcSidecars: (namespace) => lift(() => store.gcSidecars(namespace)),
    purgeNamespace: (namespace) => lift(() => store.purgeNamespace(namespace)),
    compactVectors: (vacuum) => lift(() => store.compactVectors(vacuum)),
    learnRecall: (input) => lift(() => store.learnRecall(input)),

    changes: (options) => lift(() => store.changes(options)),
    leaseAcquire: (input) => lift(() => store.leaseAcquire(input)),
    leaseRenew: (input) => lift(() => store.leaseRenew(input)),
    leaseRelease: (input) => lift(() => store.leaseRelease(input)),
    leaseStatus: (options) => lift(() => store.leaseStatus(options)),
    leaseDrop: (input) => lift(() => store.leaseDrop(input)),

    modelList: (options) => lift(() => store.modelList(options)),
    modelCreate: (input) => lift(() => store.modelCreate(input)),
    modelRead: (name, query) => lift(() => store.modelRead(name, query)),
    modelAdvance: (input) => lift(() => store.modelAdvance(input)),
    modelAdvanceBatch: (input) => lift(() => store.modelAdvanceBatch(input)),

    profile: (repository) => lift(() => store.profile(repository)),
    interpret: (input) => lift(() => store.interpret(input)),

    attachLcode: (input) => lift(() => store.attachLcode(input)),
    detachLcode: (threadId) => lift(() => store.detachLcode(threadId)),
    attachedThreads: () => lift(() => store.attachedThreads()),
    taskStatus: (input) => lift(() => store.taskStatus(input)),
    readTaskSource: (input) => lift(() => store.readTaskSource(input)),
    recordTaskCheck: (input) => lift(() => store.recordTaskCheck(input)),

    backup: (destDir) => lift(() => store.backup(destDir)),
    exportArchive: (archivePath) => lift(() => store.exportArchive(archivePath)),
    importArchive: (archivePath) => lift(() => store.importArchive(archivePath)),
  };
}

export class TaskMem extends Context.Service<TaskMem, EffectTaskMemClient>()(
  "@lucasacoutinho/taskmem/TaskMem",
) {}

export const TaskMemLive = (
  options: OpenStoreOptions = {},
): Layer.Layer<TaskMem, TaskMemTaggedError> =>
  Layer.effect(
    TaskMem,
    Effect.acquireRelease(
      lift(() => openStore(options)),
      (store) => Effect.ignore(lift(() => store.close())),
    ).pipe(Effect.map(makeEffectTaskMemClient)),
  );

export const TaskMemMemoryLive = (
  namespace = "default",
  options: Omit<OpenStoreOptions, "dbPath" | "namespace" | "mode"> = {},
): Layer.Layer<TaskMem, TaskMemTaggedError> =>
  Layer.effect(
    TaskMem,
    Effect.acquireRelease(
      lift(() => openMemoryStore(namespace, options)),
      (store) => Effect.ignore(lift(() => store.close())),
    ).pipe(Effect.map(makeEffectTaskMemClient)),
  );

export interface EffectTaskMemPool {
  readonly withStore: <A, E = never, R = never>(
    key: string,
    resolveOptions: () => OpenStoreOptions,
    fn: (client: EffectTaskMemClient) => Effect.Effect<A, E, R>,
  ) => Effect.Effect<A, E | TaskMemTaggedError, R>;
  readonly suspend: (
    key: string,
  ) => Effect.Effect<Effect.Effect<void>, TaskMemTaggedError>;
  readonly forget: (key: string) => Effect.Effect<void, TaskMemTaggedError>;
  readonly activeKeys: () => readonly string[];
  readonly close: () => Effect.Effect<void, TaskMemTaggedError>;
}

export function makeEffectTaskMemPool(pool: TaskMemPool): EffectTaskMemPool {
  return {
    withStore: <A, E = never, R = never>(
      key: string,
      resolveOptions: () => OpenStoreOptions,
      fn: (client: EffectTaskMemClient) => Effect.Effect<A, E, R>,
    ): Effect.Effect<A, E | TaskMemTaggedError, R> =>
      Effect.context<R>().pipe(
        Effect.flatMap((ctx) =>
          Effect.tryPromise({
            try: () =>
              pool.withStore(key, resolveOptions, async (store) => {
                const client = makeEffectTaskMemClient(store);
                const exit = await Effect.runPromiseExit(
                  Effect.provideContext(fn(client), ctx),
                );
                if (exit._tag === "Success") {
                  return { ok: true as const, value: exit.value };
                }
                return { ok: false as const, cause: exit.cause };
              }),
            catch: decodeNativeError,
          }),
        ),
        Effect.flatMap((outcome) =>
          outcome.ok ? Effect.succeed(outcome.value) : Effect.failCause(outcome.cause),
        ),
      ),
    suspend: (key) =>
      lift(() => pool.suspend(key)).pipe(Effect.map((resume) => Effect.sync(resume))),
    forget: (key) => lift(() => pool.forget(key)),
    activeKeys: () => pool.activeKeys(),
    close: () => lift(() => pool.close()),
  };
}

export class TaskMemPoolService extends Context.Service<TaskMemPoolService, EffectTaskMemPool>()(
  "@lucasacoutinho/taskmem/TaskMemPool",
) {}

export const TaskMemPoolLive = (
  options: StorePoolOptions = {},
): Layer.Layer<TaskMemPoolService> =>
  Layer.effect(
    TaskMemPoolService,
    Effect.acquireRelease(
      Effect.sync(() => createStorePool(options)),
      (pool) => Effect.ignore(lift(() => pool.close())),
    ).pipe(Effect.map(makeEffectTaskMemPool)),
  );

// Static Effect helpers
export const theoryCatalogEffect = (
  nativePath?: string,
): Effect.Effect<TheoryCatalog, TaskMemTaggedError> => lift(() => theoryCatalog(nativePath));

export const theoryRunEffect = (
  input: TheoryRunInput,
  nativePath?: string,
): Effect.Effect<Record<string, unknown>, TaskMemTaggedError> =>
  lift(() => theoryRun(input, nativePath));

export const backupDatabaseEffect = (
  dbPath: string,
  destDir: string,
  nativePath?: string,
): Effect.Effect<BackupResult, TaskMemTaggedError> =>
  lift(() => backupDatabase(dbPath, destDir, nativePath));

export const restoreBackupEffect = (
  input: RestoreBackupInput,
  nativePath?: string,
): Effect.Effect<Record<string, unknown>, TaskMemTaggedError> =>
  lift(() => restoreBackup(input, nativePath));

export const gitRootEffect = (
  dirPath: string,
  nativePath?: string,
): Effect.Effect<string | null, TaskMemTaggedError> => lift(() => gitRoot(dirPath, nativePath));

export const resolveWorkspaceNamespaceEffect = (
  dirPath: string,
  options?: { readonly allowTmp?: boolean; readonly nativePath?: string },
): Effect.Effect<WorkspaceNamespaceResult, TaskMemTaggedError> =>
  lift(() => resolveWorkspaceNamespace(dirPath, options));

export { namespaceForRoot, nativeVersion };
export * from "../errors.ts";
export * from "../mcp.ts";
export type * from "../types.ts";
