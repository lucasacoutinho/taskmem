//! Connection ownership and read accounting for one resident server.
use crate::{
    domain::{ErrorClass, StoreError, StoreResult},
    service::{
        OpenMode, Store, StoreConfig,
        read_counts::{self, Registration},
        store::now,
    },
    storage::events::{ReadDelta, add_read_counts},
};
use std::{
    collections::BTreeMap,
    mem,
    path::Path,
    sync::{Mutex, OnceLock},
};

struct ReadyPool {
    writer: Option<Store>,
    readers: Vec<Store>,
}

impl ReadyPool {
    fn take(&mut self, read: bool) -> Option<Store> {
        if read {
            self.readers.pop()
        } else {
            self.writer.take()
        }
    }

    fn put(&mut self, read: bool, store: Store) {
        if read {
            self.readers.push(store);
        } else {
            self.writer = Some(store);
        }
    }
}

#[derive(Default)]
enum Connections {
    #[default]
    Uninitialized,
    Ready(ReadyPool),
}

impl Connections {
    fn is_initialized(&self) -> bool {
        matches!(self, Self::Ready(_))
    }

    fn ensure_ready(
        &mut self,
        open_initial: impl FnOnce() -> StoreResult<Store>,
    ) -> StoreResult<&mut ReadyPool> {
        if matches!(self, Self::Uninitialized) {
            let store = open_initial()?;
            *self = Self::Ready(ReadyPool {
                writer: Some(store),
                readers: Vec::new(),
            });
        }
        match self {
            Self::Ready(pool) => Ok(pool),
            Self::Uninitialized => unreachable!("pool initialized above"),
        }
    }

    fn ready_mut(&mut self) -> Option<&mut ReadyPool> {
        match self {
            Self::Ready(pool) => Some(pool),
            Self::Uninitialized => None,
        }
    }
}

// The server fixes the namespace. A scoped wake can select its own repository.
type CountKey = (i64, &'static str, Option<String>);
type Counts = BTreeMap<CountKey, ReadDelta>;

fn accumulate(counts: &mut Counts, key: CountKey, delta: ReadDelta) {
    counts
        .entry(key)
        .and_modify(|entry| {
            entry.reads += delta.reads;
            entry.hits += delta.hits;
            entry.last_at = entry.last_at.max(delta.last_at);
        })
        .or_insert(delta);
}

pub(super) struct Database {
    config: StoreConfig,
    account_reads: bool,
    connections: Mutex<Connections>,
    counts: Mutex<Counts>,
    registration: OnceLock<Registration>,
}

impl Database {
    pub fn new(config: StoreConfig, account_reads: bool) -> Self {
        let registration = OnceLock::new();
        // Advertise an existing database before serving requests. Discovery
        // never opens SQLite. Missing stores register during lazy initialization.
        if account_reads
            && let Ok(Some(path)) = config.filesystem_path()
            && std::fs::symlink_metadata(&path).is_ok_and(|m| m.is_file())
            && let Ok(peer) = Registration::new(&path)
        {
            registration.set(peer).expect("new registration");
        }
        Self {
            config,
            account_reads,
            connections: Mutex::default(),
            counts: Mutex::default(),
            registration,
        }
    }

    /// Whether a request has opened the database. Background work never creates it.
    pub fn initialized(&self) -> bool {
        self.connections
            .lock()
            .expect("connection pool")
            .is_initialized()
    }

    pub fn config(&self) -> &StoreConfig {
        &self.config
    }

    pub fn in_memory(&self) -> bool {
        self.config.mode == OpenMode::InMemory || self.config.path == Path::new(":memory:")
    }

    pub fn read_only(&self) -> bool {
        self.config.mode == OpenMode::ReadOnlyExisting
    }

    // The caller holds the appropriate lane permit until the lease is returned.
    pub fn with_store<T>(
        &self,
        read: bool,
        run: impl FnOnce(&mut Store) -> StoreResult<T>,
    ) -> StoreResult<T> {
        let cached = {
            let mut idle = self.connections.lock().expect("connection pool");
            let pool = idle.ensure_ready(|| {
                let store = Store::open(self.config.clone()).map_err(|e| {
                    if self.config.mode == OpenMode::ReadWriteExisting
                        && e.class == ErrorClass::NotFound
                    {
                        StoreError::not_found(format!(
                            "No TaskMem database at {}; initialize it first",
                            self.config.path.display()
                        ))
                    } else {
                        e
                    }
                })?;
                if self.account_reads
                    && self.registration.get().is_none()
                    && let Some(path) = store.path()
                {
                    self.registration
                        .set(Registration::new(path)?)
                        .expect("initialized under pool mutex");
                }
                Ok(store)
            })?;
            pool.take(read)
        };
        let mut store = match cached {
            Some(store) => store,
            None => {
                let mut config = self.config.clone();
                config.mode = if read {
                    OpenMode::ReadOnlyExisting
                } else {
                    OpenMode::ReadWriteExisting
                };
                Store::open(config)?
            }
        };
        let result = run(&mut store);
        // A file connection with a failed I/O operation is replaced on its next lease.
        let failed = result
            .as_ref()
            .is_err_and(|e| matches!(e.class, ErrorClass::Database | ErrorClass::Io));
        if self.in_memory() || (!failed && store.raw_conn().is_autocommit()) {
            let mut idle = self.connections.lock().expect("connection pool");
            if let Some(pool) = idle.ready_mut() {
                pool.put(read, store);
            }
        }
        result
    }

    pub fn record(&self, tool: &'static str, hit: bool, repository: Option<&str>) {
        let at = now();
        let mut counts = self.counts.lock().expect("read counts");
        accumulate(
            &mut counts,
            (
                (at / 86400.).floor() as i64,
                tool,
                repository.map(str::to_owned),
            ),
            ReadDelta {
                reads: 1,
                hits: u64::from(hit),
                last_at: at,
            },
        );
    }

    pub fn synchronize_peers(&self, cancelled: impl Fn() -> bool) -> StoreResult<()> {
        read_counts::synchronize(
            self.config.filesystem_path()?.as_deref(),
            self.registration.get().map(Registration::path),
            cancelled,
        )
    }

    pub fn flush_due(&self) -> StoreResult<bool> {
        if self.pending() {
            return Ok(true);
        }
        Ok(self
            .registration
            .get()
            .map(Registration::requested)
            .transpose()?
            .unwrap_or(false))
    }

    pub fn pending(&self) -> bool {
        !self.counts.lock().expect("read counts").is_empty()
    }

    // Swap before acquiring SQLite's writer lock. Readers only contend on the map.
    pub fn flush(&self, store: &mut Store) -> StoreResult<()> {
        let registration = self.registration.get();
        let round = registration.map(Registration::begin).transpose()?.flatten();
        self.persist(store)?;
        if let (Some(registration), Some(completed)) = (registration, round) {
            registration.acknowledge(completed)?;
        }
        Ok(())
    }

    fn persist(&self, store: &mut Store) -> StoreResult<()> {
        let batch = mem::take(&mut *self.counts.lock().expect("read counts"));
        if batch.is_empty() {
            return Ok(());
        }
        let mut write = || -> StoreResult<()> {
            let tx = store
                .raw_conn_mut()
                .transaction_with_behavior(rusqlite::TransactionBehavior::Immediate)?;
            // SQLite stores the most recent repository on each (day, tool) row.
            let mut deltas: Vec<_> = batch.iter().collect();
            deltas.sort_unstable_by(|a, b| a.1.last_at.total_cmp(&b.1.last_at));
            for ((_, tool, repository), delta) in deltas {
                add_read_counts(
                    &tx,
                    &self.config.namespace,
                    tool,
                    repository.as_deref(),
                    delta,
                )?;
            }
            tx.commit()?;
            Ok(())
        };
        let result = write();
        if result.is_err() {
            let mut counts = self.counts.lock().expect("read counts");
            for (key, delta) in batch {
                accumulate(&mut counts, key, delta);
            }
        }
        result
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io;

    #[test]
    fn batched_counts_keep_the_latest_scoped_repository_and_utc_day() {
        let pool = Database::new(StoreConfig::new(":memory:", "project"), true);
        let record = |day, repo: Option<&str>, last_at| {
            accumulate(
                &mut pool.counts.lock().unwrap(),
                (day, "wake", repo.map(str::to_owned)),
                ReadDelta {
                    reads: 1,
                    hits: 1,
                    last_at,
                },
            );
        };
        record(-1, None, -0.5);
        record(0, Some("first"), 1.);
        pool.with_store(false, |store| pool.flush(store)).unwrap();
        record(0, Some("second"), 2.);
        record(0, None, 3.);
        pool.with_store(false, |store| {
            pool.flush(store)?;
            let rows = crate::storage::events::read_counts(store.raw_conn(), "project")?;
            assert_eq!(rows.len(), 2);
            assert_eq!(rows[0].day, "1969-12-31");
            assert_eq!(rows[0].last_at, -0.5);
            assert_eq!(rows[1].repository.as_deref(), Some("second"));
            assert_eq!((rows[1].reads, rows[1].hits, rows[1].last_at), (3, 3, 3.));
            Ok(())
        })
        .unwrap();
    }

    #[test]
    fn connections_are_reused_until_a_fatal_io_error() {
        let dir = tempfile::tempdir().unwrap();
        let pool = Database::new(StoreConfig::new(dir.path().join("db"), "project"), true);
        for reader in [false, true] {
            let cache_size = |store: &mut Store| -> StoreResult<i32> {
                Ok(store
                    .raw_conn()
                    .pragma_query_value(None, "cache_size", |row| row.get(0))?)
            };
            let initial = pool.with_store(reader, cache_size).unwrap();
            pool.with_store(reader, |store| {
                store
                    .raw_conn()
                    .pragma_update(None, "cache_size", initial + 1)?;
                Ok(())
            })
            .unwrap();
            assert_eq!(pool.with_store(reader, cache_size).unwrap(), initial + 1);

            let failure = pool.with_store(reader, |_| {
                Err::<(), _>(StoreError::from(io::Error::other("injected I/O failure")))
            });
            assert_eq!(failure.unwrap_err().class, ErrorClass::Io);
            assert_eq!(pool.with_store(reader, cache_size).unwrap(), initial);
        }
    }
}
