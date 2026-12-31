export {
  TaskMemAddonLoadError,
  TaskMemBusyError,
  TaskMemClosedError,
  TaskMemConflictError,
  TaskMemDatabaseError,
  TaskMemDeadlineExceededError,
  TaskMemError,
  TaskMemInternalError,
  TaskMemInvalidError,
  TaskMemIoError,
  TaskMemJsonError,
  TaskMemNotFoundError,
  TaskMemRecordError,
  TaskMemSchemaError,
  TaskMemStaleRevisionError,
  TaskMemUnsupportedArenaError,
  decodeNativeError,
  isTaskMemError,
  type FactPreconditionFailedDetail,
  type LeaseFencedDetail,
  type TaskMemConflictDetail,
  type TaskMemErrorClass,
  type TaskMemErrorInit,
  type TaskMemTaggedError,
} from "./errors.ts";

export {
  loadNativeAddon,
  resolvePlatformBinding,
  type NativeAddon,
  type NativeStoreHandle,
  type PlatformBindingInfo,
} from "./native.ts";

export {
  TaskMemStore,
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
} from "./store.ts";

export {
  createStorePool,
  type StorePoolOptions,
  type TaskMemPool,
} from "./pool.ts";

export {
  isTaskMemBinaryRunnable,
  mcpLaunchConfig,
  resolveMcpBinPath,
  resolveTaskMemBinary,
  serveMcpStdio,
  taskMemBinaryCandidates,
  taskMemBinaryName,
  type McpLaunchConfig,
  type McpLaunchOptions,
  type ResolveTaskMemBinaryOptions,
  type TaskMemBinaryCandidate,
  type TaskMemBinarySource,
} from "./mcp.ts";

export type * from "./types.ts";
