use crate::{
    domain::{Namespace, StoreError, StoreResult},
    storage::schema,
};
use rusqlite::{Connection, OpenFlags, Params, ffi};
use std::{
    collections::HashSet,
    path::Path,
    time::{Duration, Instant},
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OpenMode {
    ReadWriteCreate,
    ReadWriteExisting,
    ReadOnlyExisting,
    InMemory,
}

pub fn verify_compile_options(conn: &Connection) -> StoreResult<Vec<String>> {
    let mut stmt = conn.prepare("PRAGMA compile_options")?;
    let options = stmt
        .query_map([], |r| r.get::<_, String>(0))?
        .collect::<rusqlite::Result<Vec<_>>>()?;
    for required in [
        "ENABLE_FTS5",
        "ENABLE_STMT_SCANSTATUS",
        "SECURE_DELETE",
        "DEFAULT_FOREIGN_KEYS",
    ] {
        if !options.iter().any(|o| o == required) {
            return Err(StoreError::schema(format!("SQLite missing {required}")));
        }
    }
    if !options
        .iter()
        .any(|o| matches!(o.as_str(), "THREADSAFE=1" | "THREADSAFE=2"))
    {
        return Err(StoreError::schema("SQLite requires thread safety"));
    }
    Ok(options)
}

pub fn open(path: &Path, mode: OpenMode, namespace: &str) -> StoreResult<Connection> {
    open_internal(path, mode, namespace, None)
}
pub fn open_with_encoder(
    path: &Path,
    mode: OpenMode,
    namespace: &str,
    encoder: &str,
) -> StoreResult<Connection> {
    crate::features::vector::version_for_fingerprint(crate::domain::evidence::DIMENSION, encoder)
        .map_err(|e| StoreError::schema(e.message))?;
    open_internal(path, mode, namespace, Some(encoder))
}
fn open_internal(
    path: &Path,
    mode: OpenMode,
    namespace: &str,
    encoder: Option<&str>,
) -> StoreResult<Connection> {
    Namespace::parse(namespace)?;
    let mut conn = if mode == OpenMode::InMemory {
        Connection::open_in_memory()?
    } else {
        if path == Path::new(":memory:") || path.as_os_str().is_empty() {
            return Err(StoreError::invalid(
                "file open mode requires a database path",
            ));
        }
        if mode == OpenMode::ReadWriteCreate {
            if let Some(parent) = path.parent().filter(|p| !p.as_os_str().is_empty()) {
                std::fs::create_dir_all(parent)?;
            }
            #[cfg(unix)]
            {
                use std::os::unix::fs::OpenOptionsExt;
                match std::fs::File::options()
                    .write(true)
                    .create_new(true)
                    .mode(0o600)
                    .open(path)
                {
                    Ok(_) => (),
                    Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => (),
                    Err(e) => return Err(e.into()),
                }
            }
        } else if !path.metadata()?.is_file() {
            return Err(StoreError::not_found("expected an existing database file"));
        }
        let mut flags = if mode == OpenMode::ReadOnlyExisting {
            OpenFlags::SQLITE_OPEN_READ_ONLY
        } else {
            OpenFlags::SQLITE_OPEN_READ_WRITE
        };
        #[cfg(not(unix))]
        if mode == OpenMode::ReadWriteCreate {
            flags |= OpenFlags::SQLITE_OPEN_CREATE;
        }
        flags |= OpenFlags::SQLITE_OPEN_NO_MUTEX | OpenFlags::SQLITE_OPEN_NOFOLLOW;
        Connection::open_with_flags(path, flags)?
    };
    conn.execute_batch("PRAGMA trusted_schema=OFF; PRAGMA busy_timeout=15000; PRAGMA foreign_keys=ON; PRAGMA secure_delete=ON; PRAGMA cache_size=-2048;")?;
    verify_compile_options(&conn)?;
    schema::initialize(
        &mut conn,
        namespace,
        encoder,
        mode != OpenMode::ReadOnlyExisting,
    )?;
    Ok(conn)
}

/// Reserve the SQLite writer before acquiring any authoritative arena locks.
#[cfg(not(feature = "failpoints"))]
pub(crate) fn writer(c: &mut Connection) -> StoreResult<rusqlite::Transaction<'_>> {
    Ok(c.transaction_with_behavior(rusqlite::TransactionBehavior::Immediate)?)
}

#[cfg(feature = "failpoints")]
pub(crate) use instrumented::writer;

#[cfg(feature = "failpoints")]
mod instrumented {
    use super::*;
    use crate::platform::failpoints::{Released, stop};
    use rusqlite::Transaction;

    pub(crate) struct Writer<'c> {
        tx: Transaction<'c>,
        // Fields drop in declaration order: rollback/close precedes the signal.
        released: Released,
    }

    impl<'c> std::ops::Deref for Writer<'c> {
        type Target = Transaction<'c>;
        fn deref(&self) -> &Self::Target {
            &self.tx
        }
    }

    impl Writer<'_> {
        pub(crate) fn commit(self) -> StoreResult<()> {
            stop("sql_before_commit")?;
            self.tx.commit()?;
            drop(self.released);
            stop("sql_after_commit")?;
            Ok(())
        }
    }

    fn json_identity(c: &Connection) -> serde_json::Value {
        serde_json::json!({"database": crate::features::digest::sha256_hex(c.path().unwrap_or(":memory:").as_bytes())})
    }
    pub(crate) fn writer(c: &mut Connection) -> StoreResult<Writer<'_>> {
        let identity = json_identity(c);
        crate::platform::failpoints::lock("sql_writer_attempt", &identity)?;
        let tx = c.transaction_with_behavior(rusqlite::TransactionBehavior::Immediate)?;
        crate::platform::failpoints::lock("sql_writer_acquired", &identity)?;
        Ok(Writer {
            tx,
            released: Released("sql_writer_released", identity),
        })
    }
}

pub fn online_backup(source: &Connection, destination: &mut Connection) -> StoreResult<()> {
    if !source.is_autocommit() {
        return Err(StoreError::invalid(
            "backup requires an idle source connection",
        ));
    }
    let backup = rusqlite::backup::Backup::new(source, destination)?;
    let mut progress = Instant::now();
    loop {
        use rusqlite::backup::StepResult;
        match backup.step(256)? {
            StepResult::Done => return Ok(()),
            StepResult::More => progress = Instant::now(),
            StepResult::Busy | StepResult::Locked
                if progress.elapsed() < Duration::from_secs(15) =>
            {
                std::thread::sleep(Duration::from_millis(10))
            }
            _ => return Err(StoreError::busy("SQLite backup failed to make progress")),
        }
    }
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ScanLoop {
    pub name: String,
    pub visits: i64,
    pub loops: i64,
}
/// Measure the statement that actually performed these reads, including bound parameters.
pub fn scanstatus(conn: &Connection, sql: &str, params: impl Params) -> StoreResult<Vec<ScanLoop>> {
    // rusqlite owns statement finalization. Discover the new handle by set
    // difference while holding the exclusively thread-affine connection borrow.
    let statements = || {
        let mut handles = HashSet::new();
        let mut p = std::ptr::null_mut();
        loop {
            p = unsafe { ffi::sqlite3_next_stmt(conn.handle(), p) };
            if p.is_null() {
                break;
            }
            handles.insert(p);
        }
        handles
    };
    let prior = statements();
    let mut stmt = conn.prepare(sql)?;
    if !stmt.readonly() {
        return Err(StoreError::invalid("scanstatus requires a read statement"));
    }
    let now = statements();
    let mut added = now.difference(&prior);
    let handle = *added
        .next()
        .ok_or_else(|| StoreError::internal("missing prepared statement"))?;
    if added.next().is_some() {
        return Err(StoreError::internal("ambiguous statement handle"));
    }
    let mut rows = stmt.query(params)?;
    while rows.next()?.is_some() {}
    let mut result = Vec::new();
    for idx in 0.. {
        let mut visits = 0i64;
        let mut loops = 0i64;
        let mut name: *const std::ffi::c_char = std::ptr::null();
        // All output types match the corresponding SQLite scanstatus opcode.
        unsafe {
            if ffi::sqlite3_stmt_scanstatus(
                handle,
                idx,
                ffi::SQLITE_SCANSTAT_NVISIT,
                (&raw mut visits).cast(),
            ) != 0
            {
                break;
            }
            ffi::sqlite3_stmt_scanstatus(
                handle,
                idx,
                ffi::SQLITE_SCANSTAT_NLOOP,
                (&raw mut loops).cast(),
            );
            ffi::sqlite3_stmt_scanstatus(
                handle,
                idx,
                ffi::SQLITE_SCANSTAT_NAME,
                (&raw mut name).cast(),
            );
        }
        let name = if name.is_null() {
            String::new()
        } else {
            unsafe { std::ffi::CStr::from_ptr(name) }
                .to_string_lossy()
                .into_owned()
        };
        result.push(ScanLoop {
            name,
            visits,
            loops,
        });
    }
    Ok(result)
}
