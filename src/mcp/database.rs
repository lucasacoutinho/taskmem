//! Connection ownership and read accounting for one resident server.
use crate::{
    domain::{ErrorClass, StoreError, StoreResult},
    service::{OpenMode, Store, StoreConfig, store::now},
    storage::events::{ReadDelta, add_read_counts},
};
use std::{collections::BTreeMap, mem, path::Path, sync::Mutex};

#[derive(Default)]
struct Connections {
    initialized: bool,
    writer: Option<Store>,
    readers: Vec<Store>,
}

// The server fixes the namespace. A scoped wake can select its own repository.
type Counts = BTreeMap<(i64, &'static str, Option<String>), ReadDelta>;

pub(super) struct Database {
    config: StoreConfig,
    connections: Mutex<Connections>,
    counts: Mutex<Counts>,
}

impl Database {
    pub fn new(config: StoreConfig) -> Self {
        Self {
            config,
            connections: Mutex::default(),
            counts: Mutex::default(),
        }
    }

    pub fn in_memory(&self) -> bool {
        self.config.mode == OpenMode::InMemory || self.config.path == Path::new(":memory:")
    }

    // The caller holds the appropriate lane permit until the lease is returned.
    pub fn with_store<T>(
        &self,
        read: bool,
        run: impl FnOnce(&mut Store) -> StoreResult<T>,
    ) -> StoreResult<T> {
        let mut idle = self.connections.lock().expect("connection pool");
        if !idle.initialized {
            idle.writer = Some(Store::open(self.config.clone()).map_err(|e| {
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
            })?);
            idle.initialized = true;
        }
        let cached = if read {
            idle.readers.pop()
        } else {
            idle.writer.take()
        };
        drop(idle);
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
            if read {
                idle.readers.push(store);
            } else {
                idle.writer = Some(store);
            }
        }
        result
    }

    pub fn record(&self, tool: &'static str, hit: bool, repository: Option<&str>) {
        let at = now();
        let mut counts = self.counts.lock().expect("read counts");
        let entry = counts
            .entry((
                (at / 86400.).floor() as i64,
                tool,
                repository.map(str::to_owned),
            ))
            .or_default();
        entry.reads += 1;
        entry.hits += u64::from(hit);
        entry.last_at = entry.last_at.max(at);
    }

    pub fn pending(&self) -> bool {
        !self.counts.lock().expect("read counts").is_empty()
    }

    // Swap before acquiring SQLite's writer lock. Readers only contend on the map.
    pub fn flush(&self, store: &mut Store) -> StoreResult<()> {
        let batch = mem::take(&mut *self.counts.lock().expect("read counts"));
        if batch.is_empty() {
            return Ok(());
        }
        let mut write = || -> StoreResult<()> {
            let tx = store
                .raw_conn_mut()
                .transaction_with_behavior(rusqlite::TransactionBehavior::Immediate)?;
            for ((_, tool, repository), delta) in &batch {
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
                let entry = counts.entry(key).or_default();
                entry.reads += delta.reads;
                entry.hits += delta.hits;
                entry.last_at = entry.last_at.max(delta.last_at);
            }
        }
        result
    }
}
