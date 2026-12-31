import { TaskMemClosedError } from "./errors.ts";
import { openStore, type TaskMemStore } from "./store.ts";
import type { OpenStoreOptions } from "./types.ts";

export interface StorePoolOptions {
  /** Maximum number of simultaneously open stores before LRU idle eviction. Default: 32. */
  readonly maxStores?: number;
  /** Milliseconds an idle store may stay open before automatic closure. Default: 5 minutes. */
  readonly idleTimeoutMs?: number;
  /** Default native addon path passed to every opened store. */
  readonly nativePath?: string;
}

interface PoolEntry {
  store: TaskMemStore | undefined;
  opening: Promise<TaskMemStore> | undefined;
  dbPath: string | undefined;
  namespace: string | undefined;
  inFlight: number;
  lastUsedAt: number;
  idleTimer: ReturnType<typeof setTimeout> | undefined;
  drainWaiters: Array<() => void>;
}

interface SuspensionState {
  count: number;
  waiters: Array<() => void>;
}

/**
 * In-process multi-store manager for applications (such as `lbot`) that isolate memory per Space
 * or tenant across separate SQLite files and need LRU file-descriptor bounding plus clean
 * suspend/drain/close barriers for backups and deletions.
 */
export interface TaskMemPool extends AsyncDisposable {
  /**
   * Acquires the store for `key` (opening it lazily via `resolveOptions` when needed), runs `fn`,
   * and keeps the store warm for reuse. Waits automatically while `key` is suspended.
   */
  readonly withStore: <A>(
    key: string,
    resolveOptions: () => OpenStoreOptions,
    fn: (store: TaskMemStore) => Promise<A>,
  ) => Promise<A>;

  /**
   * Suspends `key`: waits for in-flight operations to finish, closes its SQLite handle cleanly,
   * and holds subsequent `withStore(key, ...)` calls until the returned `resume()` function runs.
   * Multiple concurrent suspensions on the same key nest cleanly.
   */
  readonly suspend: (key: string) => Promise<() => void>;

  /** Drains and closes `key`, dropping it from the pool. */
  readonly forget: (key: string) => Promise<void>;

  /** Currently cached keys (open or opening). */
  readonly activeKeys: () => readonly string[];

  /** Closes all open stores and rejects subsequent calls with `TaskMemClosedError`. */
  readonly close: () => Promise<void>;
}

export function createStorePool(options: StorePoolOptions = {}): TaskMemPool {
  const maxStores = Math.max(1, options.maxStores ?? 32);
  const idleTimeoutMs = options.idleTimeoutMs ?? 5 * 60 * 1000;
  const entries = new Map<string, PoolEntry>();
  const suspensions = new Map<string, SuspensionState>();
  let closed = false;

  const clearIdle = (entry: PoolEntry) => {
    if (entry.idleTimer !== undefined) {
      clearTimeout(entry.idleTimer);
      entry.idleTimer = undefined;
    }
  };

  const notifyDrained = (entry: PoolEntry) => {
    if (entry.inFlight === 0 && entry.drainWaiters.length > 0) {
      const waiters = entry.drainWaiters.splice(0, entry.drainWaiters.length);
      for (const resolve of waiters) resolve();
    }
  };

  const closeEntry = async (key: string, entry: PoolEntry): Promise<void> => {
    clearIdle(entry);
    if (entry.opening) {
      try {
        const opened = await entry.opening;
        if (!entry.store) entry.store = opened;
      } catch {
        // Opening already failed; nothing to close.
      } finally {
        entry.opening = undefined;
      }
    }
    const store = entry.store;
    entry.store = undefined;
    if (entries.get(key) === entry && entry.inFlight === 0) {
      entries.delete(key);
    }
    if (store && !store.isClosed) {
      await store.close();
    }
  };

  const scheduleIdle = (key: string, entry: PoolEntry) => {
    clearIdle(entry);
    if (idleTimeoutMs <= 0 || closed) return;
    const timer = setTimeout(() => {
      if (entry.inFlight === 0 && entries.get(key) === entry) {
        void closeEntry(key, entry);
      }
    }, idleTimeoutMs);
    timer.unref?.();
    entry.idleTimer = timer;
  };

  const evictIfNeeded = async (excludeKey: string): Promise<void> => {
    if (entries.size <= maxStores) return;
    const candidates = [...entries.entries()]
      .filter(([k, e]) => k !== excludeKey && e.inFlight === 0 && !e.opening)
      .sort((a, b) => a[1].lastUsedAt - b[1].lastUsedAt);
    let excess = entries.size - maxStores;
    for (const [k, e] of candidates) {
      if (excess <= 0) break;
      await closeEntry(k, e);
      excess--;
    }
  };

  const waitWhileSuspended = async (key: string): Promise<void> => {
    while (true) {
      if (closed) {
        throw new TaskMemClosedError({
          class: "closed",
          cliType: "ClosedPoolError",
          message: "TaskMemPool is closed",
        });
      }
      const state = suspensions.get(key);
      if (!state || state.count === 0) return;
      await new Promise<void>((resolve) => {
        state.waiters.push(resolve);
      });
    }
  };

  const acquire = async (
    key: string,
    resolveOptions: () => OpenStoreOptions,
  ): Promise<{ readonly entry: PoolEntry; readonly store: TaskMemStore }> => {
    while (true) {
      await waitWhileSuspended(key);
      const opts = resolveOptions();
      const targetDb = opts.dbPath ?? "~/.taskmem/memory.sqlite3";
      const targetNs = opts.namespace ?? "default";

      let entry = entries.get(key);
      if (
        entry &&
        entry.store &&
        !entry.store.isClosed &&
        (entry.dbPath !== targetDb || entry.namespace !== targetNs)
      ) {
        if (entry.inFlight > 0) {
          await new Promise<void>((resolve) => {
            entry!.drainWaiters.push(resolve);
          });
          continue;
        }
        await closeEntry(key, entry);
        entry = undefined;
      }

      if (!entry) {
        entry = {
          store: undefined,
          opening: undefined,
          dbPath: targetDb,
          namespace: targetNs,
          inFlight: 0,
          lastUsedAt: Date.now(),
          idleTimer: undefined,
          drainWaiters: [],
        };
        entries.set(key, entry);
      }

      clearIdle(entry);
      entry.inFlight++;
      entry.lastUsedAt = Date.now();

      try {
        if (!entry.store || entry.store.isClosed) {
          let openingPromise = entry.opening;
          if (!openingPromise) {
            const merged: OpenStoreOptions =
              options.nativePath !== undefined && opts.nativePath === undefined
                ? { ...opts, nativePath: options.nativePath }
                : opts;
            openingPromise = openStore(merged);
            entry.opening = openingPromise;
          }
          try {
            const opened = await openingPromise;
            if (entry.opening === openingPromise) {
              entry.opening = undefined;
            }
            entry.store = opened;
            entry.dbPath = targetDb;
            entry.namespace = targetNs;
          } catch (openErr) {
            if (entry.opening === openingPromise) {
              entry.opening = undefined;
            }
            throw openErr;
          }
          await evictIfNeeded(key);
        }
        return { entry, store: entry.store };
      } catch (err) {
        entry.inFlight--;
        if (entry.inFlight === 0 && !entry.store && !entry.opening) {
          entries.delete(key);
        }
        notifyDrained(entry);
        throw err;
      }
    }
  };

  const withStore = async <A>(
    key: string,
    resolveOptions: () => OpenStoreOptions,
    fn: (store: TaskMemStore) => Promise<A>,
  ): Promise<A> => {
    const { entry, store } = await acquire(key, resolveOptions);
    try {
      return await fn(store);
    } finally {
      entry.inFlight--;
      entry.lastUsedAt = Date.now();
      notifyDrained(entry);
      if (entry.inFlight === 0 && entries.get(key) === entry) {
        scheduleIdle(key, entry);
      }
    }
  };

  const suspend = async (key: string): Promise<() => void> => {
    if (closed) {
      throw new TaskMemClosedError({
        class: "closed",
        cliType: "ClosedPoolError",
        message: "TaskMemPool is closed",
      });
    }
    let state = suspensions.get(key);
    if (!state) {
      state = { count: 0, waiters: [] };
      suspensions.set(key, state);
    }
    state.count++;

    const entry = entries.get(key);
    if (entry) {
      clearIdle(entry);
      while (entry.inFlight > 0) {
        await new Promise<void>((resolve) => {
          entry.drainWaiters.push(resolve);
        });
      }
      await closeEntry(key, entry);
    }

    let resumed = false;
    return () => {
      if (resumed) return;
      resumed = true;
      const current = suspensions.get(key);
      if (!current) return;
      current.count = Math.max(0, current.count - 1);
      if (current.count === 0) {
        suspensions.delete(key);
        const waiters = current.waiters.splice(0, current.waiters.length);
        for (const resolve of waiters) resolve();
      }
    };
  };

  const forget = async (key: string): Promise<void> => {
    const resume = await suspend(key);
    resume();
  };

  const close = async (): Promise<void> => {
    if (closed) return;
    closed = true;
    for (const state of suspensions.values()) {
      const waiters = state.waiters.splice(0, state.waiters.length);
      for (const resolve of waiters) resolve();
    }
    suspensions.clear();

    const snapshot = [...entries.entries()];
    await Promise.all(
      snapshot.map(async ([key, entry]) => {
        clearIdle(entry);
        while (entry.inFlight > 0) {
          await new Promise<void>((resolve) => {
            entry.drainWaiters.push(resolve);
          });
        }
        await closeEntry(key, entry);
      }),
    );
    entries.clear();
  };

  return {
    withStore,
    suspend,
    forget,
    activeKeys: () => [...entries.keys()],
    close,
    [Symbol.asyncDispose]: close,
  };
}
