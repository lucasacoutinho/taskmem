//! Background rebuilds of the server namespace's sidecar metric snapshot.
//!
//! The library decides when a snapshot is due. This module only decides when to ask:
//! after request activity, at most once per check interval, on a pooled reader whose
//! permit is free. A due rebuild runs on its own short-lived connection, never on the
//! pooled writer, so `note` and `fact` keep their lane. At most one rebuild runs, and
//! [`Refresher::stop`] cancels and joins it before the server returns.
use super::database::Database;
use crate::{
    domain::{ErrorClass, StoreError},
    service::{
        OpenMode, Store, StoreConfig,
        refresh::{RefreshOutcome, RefreshPolicy},
    },
};
use std::{
    sync::{
        Arc, Mutex, PoisonError,
        atomic::{AtomicBool, Ordering},
    },
    time::{Duration, Instant},
};
use tokio::{sync::Semaphore, task::JoinHandle};

/// Shortest spacing between two due checks.
const CHECK_INTERVAL: Duration = Duration::from_secs(10);
/// Spacing after a failed check or rebuild.
const FAILURE_BACKOFF: Duration = Duration::from_secs(60);
/// A rebuild yields to other writers instead of waiting the store's full busy timeout.
const BUSY_TIMEOUT: Duration = Duration::from_millis(250);

struct Schedule {
    next_check: Instant,
    task: Option<JoinHandle<()>>,
}

pub(super) struct Refresher {
    /// Where a rebuild opens its connection; `None` disables refresh.
    target: Option<StoreConfig>,
    policy: RefreshPolicy,
    interval: Duration,
    requested: Arc<AtomicBool>,
    stopping: Arc<AtomicBool>,
    schedule: Arc<Mutex<Schedule>>,
}

impl Refresher {
    /// Refresh is off for in-memory and read-only stores and for profile-only servers.
    pub fn new(database: &Database, enabled: bool) -> Self {
        Self::with_policy(database, enabled, RefreshPolicy::default(), CHECK_INTERVAL)
    }

    fn with_policy(
        database: &Database,
        enabled: bool,
        policy: RefreshPolicy,
        interval: Duration,
    ) -> Self {
        let config = database.config();
        let target = (enabled
            && !database.in_memory()
            && config.mode != OpenMode::ReadOnlyExisting)
            .then(|| StoreConfig {
                mode: OpenMode::ReadWriteExisting,
                ..config.clone()
            });
        Self {
            target,
            policy,
            interval,
            requested: Arc::default(),
            stopping: Arc::default(),
            schedule: Arc::new(Mutex::new(Schedule {
                next_check: Instant::now(),
                task: None,
            })),
        }
    }

    /// Record request activity. The next tick may then check the snapshot.
    pub fn touch(&self) {
        if self.target.is_some() {
            self.requested.store(true, Ordering::Release);
        }
    }

    /// Start a due check, and a rebuild if one is due, without waiting for either.
    pub fn tick(&self, database: &Arc<Database>, readers: &Arc<Semaphore>) {
        let Some(target) = &self.target else { return };
        if self.stopping.load(Ordering::Acquire) || !database.initialized() {
            return;
        }
        let mut schedule = self.schedule.lock().unwrap_or_else(PoisonError::into_inner);
        if schedule.task.as_ref().is_some_and(|t| !t.is_finished())
            || Instant::now() < schedule.next_check
            || !self.requested.swap(false, Ordering::AcqRel)
        {
            return;
        }
        // Checking waits for no request: a busy reader lane defers it to a later tick.
        let Ok(permit) = readers.clone().try_acquire_owned() else {
            self.requested.store(true, Ordering::Release);
            return;
        };
        schedule.next_check = Instant::now() + self.interval;
        let database = database.clone();
        let target = target.clone();
        let policy = self.policy;
        let requested = self.requested.clone();
        let stopping = self.stopping.clone();
        let shared = self.schedule.clone();
        schedule.task = Some(tokio::task::spawn_blocking(move || {
            let due = {
                let _permit = permit;
                database.with_store(true, |store| store.metric_refresh_due(&policy))
            };
            let result = match due {
                Ok(true) if !stopping.load(Ordering::Acquire) => {
                    rebuild(target, &policy, &|| stopping.load(Ordering::Acquire))
                }
                Ok(_) => Ok(RefreshOutcome::NotDue),
                Err(e) => Err(e),
            };
            let retry = match result {
                Ok(RefreshOutcome::NotDue | RefreshOutcome::ReadOnly) => None,
                Ok(RefreshOutcome::Published { .. }) => None,
                // Sources moved on during the build; the next interval tries again.
                Ok(RefreshOutcome::Superseded) => Some(Duration::ZERO),
                Err(e) if matches!(e.class, ErrorClass::Busy | ErrorClass::DeadlineExceeded) => {
                    Some(FAILURE_BACKOFF)
                }
                Err(e) => {
                    eprintln!("TaskMem metric snapshot refresh failed: {e}");
                    Some(FAILURE_BACKOFF)
                }
            };
            if let Some(delay) = retry {
                requested.store(true, Ordering::Release);
                let mut schedule = shared.lock().unwrap_or_else(PoisonError::into_inner);
                schedule.next_check = schedule.next_check.max(Instant::now() + delay);
            }
        }));
    }

    /// Cancel any running rebuild and wait for it. Later ticks do nothing.
    pub async fn stop(&self) {
        self.stopping.store(true, Ordering::Release);
        let task = self
            .schedule
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .task
            .take();
        if let Some(task) = task
            && let Err(e) = task.await
        {
            eprintln!("TaskMem metric snapshot refresh failed: {e}");
        }
    }
}

fn rebuild(
    target: StoreConfig,
    policy: &RefreshPolicy,
    cancelled: &dyn Fn() -> bool,
) -> Result<RefreshOutcome, StoreError> {
    let mut store = Store::open(target)?;
    store.raw_conn().busy_timeout(BUSY_TIMEOUT)?;
    let outcome = store.refresh_metric_snapshot(policy, cancelled);
    store.close()?;
    outcome
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{domain::EventKind, storage::events::Note};

    fn note(text: String) -> Note {
        Note {
            text,
            kind: EventKind::Note,
            key: None,
            source: None,
            tags: vec![],
            pin: false,
            event_time: None,
            idempotency_key: None,
        }
    }

    fn runtime() -> tokio::runtime::Runtime {
        tokio::runtime::Builder::new_current_thread()
            .enable_all()
            .build()
            .unwrap()
    }

    fn status(database: &Database) -> String {
        database.with_store(false, |s| s.committed_stats()).unwrap()["index_status"]
            .as_str()
            .unwrap()
            .to_owned()
    }

    fn write(database: &Database, from: usize, to: usize) {
        database
            .with_store(false, |s| {
                for i in from..to {
                    s.note(&note(format!("synthetic refresh note {i}")))?;
                }
                Ok(())
            })
            .unwrap();
    }

    fn sidecars_of(db: &std::path::Path) -> Vec<String> {
        let mut dir = db.as_os_str().to_owned();
        dir.push(".sidecars");
        std::fs::read_dir(dir).map_or_else(
            |_| vec![],
            |entries| {
                entries
                    .map(|e| e.unwrap().file_name().into_string().unwrap())
                    .collect()
            },
        )
    }

    // Run one tick and wait for the check it started, like a later `stop` would.
    async fn settle(refresher: &Refresher, database: &Arc<Database>, readers: &Arc<Semaphore>) {
        refresher.tick(database, readers);
        let task = refresher.schedule.lock().unwrap().task.take();
        if let Some(task) = task {
            task.await.unwrap();
        }
    }

    #[test]
    fn rebuilds_after_threshold_and_throttles_single_writes() {
        let dir = tempfile::tempdir().unwrap();
        let database = Arc::new(Database::new(
            StoreConfig::new(dir.path().join("store.db"), "synthetic"),
            true,
        ));
        let readers = Arc::new(Semaphore::new(4));
        let refresher =
            Refresher::with_policy(&database, true, RefreshPolicy::default(), Duration::ZERO);
        runtime().block_on(async {
            // Ticks before the first request never open or create the database.
            refresher.touch();
            settle(&refresher, &database, &readers).await;
            assert!(!dir.path().join("store.db").exists());

            write(&database, 0, 31);
            refresher.touch();
            settle(&refresher, &database, &readers).await;
            assert_eq!(status(&database), "absent");

            write(&database, 31, 32);
            refresher.touch();
            settle(&refresher, &database, &readers).await;
            assert_eq!(status(&database), "fresh");

            // Each single write afterwards leaves the snapshot stale until the threshold.
            for i in 32..63 {
                write(&database, i, i + 1);
                refresher.touch();
                settle(&refresher, &database, &readers).await;
                assert_eq!(status(&database), "stale", "write {i}");
            }
            write(&database, 63, 64);
            refresher.touch();
            settle(&refresher, &database, &readers).await;
            assert_eq!(status(&database), "fresh");

            // Without request activity a tick does not check at all.
            write(&database, 64, 96);
            settle(&refresher, &database, &readers).await;
            assert_eq!(status(&database), "stale");
            refresher.stop().await;
        });
        let sidecars = sidecars_of(&dir.path().join("store.db"));
        assert_eq!(sidecars.len(), 1, "{sidecars:?}");
        assert!(sidecars[0].ends_with(".tmidx"));
    }

    #[test]
    fn a_busy_reader_lane_defers_the_check() {
        let dir = tempfile::tempdir().unwrap();
        let database = Arc::new(Database::new(
            StoreConfig::new(dir.path().join("store.db"), "synthetic"),
            true,
        ));
        let readers = Arc::new(Semaphore::new(1));
        let refresher =
            Refresher::with_policy(&database, true, RefreshPolicy::default(), Duration::ZERO);
        write(&database, 0, 32);
        runtime().block_on(async {
            refresher.touch();
            let held = readers.clone().try_acquire_owned().unwrap();
            settle(&refresher, &database, &readers).await;
            assert_eq!(status(&database), "absent");
            drop(held);
            // The deferred request survives without new activity.
            settle(&refresher, &database, &readers).await;
            assert_eq!(status(&database), "fresh");
            refresher.stop().await;
        });
    }

    #[test]
    fn stop_joins_a_running_check_and_skips_the_rebuild() {
        let dir = tempfile::tempdir().unwrap();
        let db = dir.path().join("store.db");
        // A rollback journal lets an external lock stall the pooled reader's check.
        let mut store = Store::open(StoreConfig::new(&db, "synthetic")).unwrap();
        for i in 0..64 {
            store
                .note(&note(format!("synthetic refresh note {i}")))
                .unwrap();
        }
        store
            .raw_conn()
            .execute_batch("PRAGMA journal_mode=DELETE")
            .unwrap();
        store.close().unwrap();
        let database = Arc::new(Database::new(StoreConfig::new(&db, "synthetic"), true));
        database.with_store(false, |_| Ok(())).unwrap();
        database.with_store(true, |_| Ok(())).unwrap();
        let readers = Arc::new(Semaphore::new(4));
        let refresher =
            Refresher::with_policy(&database, true, RefreshPolicy::default(), Duration::ZERO);
        let lock = rusqlite::Connection::open(&db).unwrap();
        lock.execute_batch("BEGIN EXCLUSIVE").unwrap();
        let released = Arc::new(AtomicBool::new(false));
        runtime().block_on(async {
            refresher.touch();
            refresher.tick(&database, &readers);
            assert!(refresher.schedule.lock().unwrap().task.is_some());
            let release = std::thread::spawn({
                let released = released.clone();
                move || {
                    std::thread::sleep(Duration::from_millis(300));
                    released.store(true, Ordering::Release);
                    lock.execute_batch("ROLLBACK").unwrap();
                }
            });
            // The check cannot finish while the lock is held, so returning proves the join.
            refresher.stop().await;
            assert!(released.load(Ordering::Acquire));
            release.join().unwrap();
            assert!(refresher.schedule.lock().unwrap().task.is_none());
            refresher.touch();
            refresher.tick(&database, &readers);
            assert!(refresher.schedule.lock().unwrap().task.is_none());
        });
        // The check found the snapshot due, but a stopping server starts no rebuild.
        assert_eq!(status(&database), "absent");
        assert!(sidecars_of(&db).is_empty());
    }

    #[test]
    fn disabled_for_memory_read_only_and_profile_servers() {
        let memory = Database::new(StoreConfig::new(":memory:", "synthetic"), true);
        assert!(Refresher::new(&memory, true).target.is_none());
        let mut config = StoreConfig::new("/nonexistent/store.db", "synthetic");
        config.mode = OpenMode::ReadOnlyExisting;
        assert!(
            Refresher::new(&Database::new(config, true), true)
                .target
                .is_none()
        );
        let file = Database::new(StoreConfig::new("/nonexistent/store.db", "synthetic"), true);
        assert!(Refresher::new(&file, false).target.is_none());
        assert!(Refresher::new(&file, true).target.is_some());
    }
}
