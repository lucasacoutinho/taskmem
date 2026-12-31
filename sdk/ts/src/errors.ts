/**
 * Discriminated error hierarchy mirroring Rust `taskmem::domain::ErrorClass` plus SDK lifecycle
 * errors. Every concrete error carries a `_tag` for both plain `instanceof` and Effect `catchTag`.
 */

export type TaskMemErrorClass =
  | "invalid"
  | "json"
  | "schema"
  | "not_found"
  | "conflict"
  | "stale_revision"
  | "busy"
  | "deadline_exceeded"
  | "unsupported_arena"
  | "record"
  | "database"
  | "io"
  | "internal"
  | "closed"
  | "addon_load";

export interface FactPreconditionFailedDetail {
  readonly type: "fact_precondition_failed";
  readonly key: string;
  readonly expected: {
    readonly if_absent?: boolean;
    readonly seq?: number;
    readonly revision?: number;
  };
  readonly current: {
    readonly seq: number | null;
    readonly revision: number;
  };
}

export interface LeaseFencedDetail {
  readonly type: "lease_fenced";
  readonly scope?: string;
  readonly holder?: string;
  readonly presented_epoch?: number;
  readonly current_epoch?: number;
  readonly [key: string]: unknown;
}

export type TaskMemConflictDetail = FactPreconditionFailedDetail | LeaseFencedDetail;

export interface TaskMemErrorInit {
  readonly class: TaskMemErrorClass;
  readonly cliType: string;
  readonly message: string;
  readonly unknownOutcome?: boolean;
  readonly detail?: unknown;
  readonly cause?: unknown;
}

export class TaskMemError extends Error {
  readonly _tag: string = "TaskMemError";
  readonly category: TaskMemErrorClass;
  readonly cliType: string;
  readonly unknownOutcome: boolean;
  readonly detail: unknown;

  constructor(init: TaskMemErrorInit) {
    super(init.message, init.cause !== undefined ? { cause: init.cause } : undefined);
    this.name = new.target.name;
    this.category = init.class;
    this.cliType = init.cliType;
    this.unknownOutcome = init.unknownOutcome ?? false;
    this.detail = init.detail ?? null;
  }
}

export class TaskMemInvalidError extends TaskMemError {
  override readonly _tag = "TaskMemInvalidError" as const;
}

export class TaskMemJsonError extends TaskMemError {
  override readonly _tag = "TaskMemJsonError" as const;
}

export class TaskMemSchemaError extends TaskMemError {
  override readonly _tag = "TaskMemSchemaError" as const;
}

export class TaskMemNotFoundError extends TaskMemError {
  override readonly _tag = "TaskMemNotFoundError" as const;
}

export class TaskMemConflictError extends TaskMemError {
  override readonly _tag = "TaskMemConflictError" as const;

  get conflictDetail(): TaskMemConflictDetail | null {
    if (
      this.detail !== null &&
      typeof this.detail === "object" &&
      "type" in this.detail &&
      (this.detail.type === "fact_precondition_failed" || this.detail.type === "lease_fenced")
    ) {
      return this.detail as TaskMemConflictDetail;
    }
    return null;
  }
}

export class TaskMemStaleRevisionError extends TaskMemError {
  override readonly _tag = "TaskMemStaleRevisionError" as const;
}

export class TaskMemBusyError extends TaskMemError {
  override readonly _tag = "TaskMemBusyError" as const;
}

export class TaskMemDeadlineExceededError extends TaskMemError {
  override readonly _tag = "TaskMemDeadlineExceededError" as const;
}

export class TaskMemUnsupportedArenaError extends TaskMemError {
  override readonly _tag = "TaskMemUnsupportedArenaError" as const;
}

export class TaskMemRecordError extends TaskMemError {
  override readonly _tag = "TaskMemRecordError" as const;
}

export class TaskMemDatabaseError extends TaskMemError {
  override readonly _tag = "TaskMemDatabaseError" as const;
}

export class TaskMemIoError extends TaskMemError {
  override readonly _tag = "TaskMemIoError" as const;
}

export class TaskMemInternalError extends TaskMemError {
  override readonly _tag = "TaskMemInternalError" as const;
}

export class TaskMemClosedError extends TaskMemError {
  override readonly _tag = "TaskMemClosedError" as const;
}

export class TaskMemAddonLoadError extends TaskMemError {
  override readonly _tag = "TaskMemAddonLoadError" as const;
}

export type TaskMemTaggedError =
  | TaskMemInvalidError
  | TaskMemJsonError
  | TaskMemSchemaError
  | TaskMemNotFoundError
  | TaskMemConflictError
  | TaskMemStaleRevisionError
  | TaskMemBusyError
  | TaskMemDeadlineExceededError
  | TaskMemUnsupportedArenaError
  | TaskMemRecordError
  | TaskMemDatabaseError
  | TaskMemIoError
  | TaskMemInternalError
  | TaskMemClosedError
  | TaskMemAddonLoadError;

export function isTaskMemError(value: unknown): value is TaskMemTaggedError {
  return value instanceof TaskMemError;
}

const NATIVE_ERROR_PREFIX = "TASKMEM_ERR:";

interface EncodedNativeError {
  class?: string;
  cli_type?: string;
  message?: string;
  unknown_outcome?: boolean;
  detail?: unknown;
}

function fromInit(init: TaskMemErrorInit): TaskMemTaggedError {
  switch (init.class) {
    case "invalid":
      return new TaskMemInvalidError(init);
    case "json":
      return new TaskMemJsonError(init);
    case "schema":
      return new TaskMemSchemaError(init);
    case "not_found":
      return new TaskMemNotFoundError(init);
    case "conflict":
      return new TaskMemConflictError(init);
    case "stale_revision":
      return new TaskMemStaleRevisionError(init);
    case "busy":
      return new TaskMemBusyError(init);
    case "deadline_exceeded":
      return new TaskMemDeadlineExceededError(init);
    case "unsupported_arena":
      return new TaskMemUnsupportedArenaError(init);
    case "record":
      return new TaskMemRecordError(init);
    case "database":
      return new TaskMemDatabaseError(init);
    case "io":
      return new TaskMemIoError(init);
    case "closed":
      return new TaskMemClosedError(init);
    case "addon_load":
      return new TaskMemAddonLoadError(init);
    default:
      return new TaskMemInternalError({ ...init, class: "internal" });
  }
}

export function decodeNativeError(err: unknown): TaskMemTaggedError {
  if (isTaskMemError(err)) return err;
  const rawMessage = err instanceof Error ? err.message : String(err);
  const idx = rawMessage.indexOf(NATIVE_ERROR_PREFIX);
  if (idx >= 0) {
    const jsonPart = rawMessage.slice(idx + NATIVE_ERROR_PREFIX.length);
    try {
      const parsed = JSON.parse(jsonPart) as EncodedNativeError;
      return fromInit({
        class: (parsed.class ?? "internal") as TaskMemErrorClass,
        cliType: parsed.cli_type ?? "RuntimeError",
        message: parsed.message ?? rawMessage,
        unknownOutcome: Boolean(parsed.unknown_outcome),
        detail: parsed.detail ?? null,
        cause: err,
      });
    } catch {
      // Fall through to internal error
    }
  }
  return new TaskMemInternalError({
    class: "internal",
    cliType: "RuntimeError",
    message: rawMessage,
    cause: err,
  });
}
