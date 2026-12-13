//! A report can request a flush from every resident MCP server using its database.
//! The two temporary files carry only advisory locks and a flush generation.
//!
//! A registration locks an unpublished file, creates the `.request` sibling, and
//! only then renames that locked file to `.live`. Drop unlinks both names before
//! it releases the lock. A `.live` or `.pending` file whose lock is free belongs
//! to a server that was killed. `Registration::new` and `synchronize` each make
//! one pass over those files, then unlink a `.request` file once its `.live` and
//! `.pending` names are both gone.
use crate::{
    domain::{StoreError, StoreResult},
    features::digest::sha256_hex,
    storage::io::filesystem::create_private_file,
};
use std::{
    ffi::OsStr,
    fs::{self, File, TryLockError},
    io,
    path::{Path, PathBuf},
    time::{Duration, Instant},
};
use tempfile::{NamedTempFile, TempPath};

fn prefix(db: &Path) -> StoreResult<String> {
    let name = db
        .file_name()
        .ok_or_else(|| StoreError::invalid("missing database filename"))?;
    Ok(format!(
        ".taskmem-reads-{}-",
        &sha256_hex(name.as_encoded_bytes())[..32]
    ))
}

fn valid_id(id: &str) -> bool {
    id.len() == 16 && id.bytes().all(|byte| byte.is_ascii_alphanumeric())
}

fn missing(error: &io::Error) -> bool {
    error.kind() == io::ErrorKind::NotFound
}

/// True when a marker is gone or, on Windows, already marked delete-pending by a
/// concurrent sweeper or dropping owner that still briefly holds an open handle.
fn gone(error: &io::Error) -> bool {
    if missing(error) {
        return true;
    }
    #[cfg(windows)]
    if error.raw_os_error() == Some(windows_sys::Win32::Foundation::ERROR_ACCESS_DENIED as i32) {
        return true;
    }
    false
}

fn marker_id<'a>(name: &'a OsStr, prefix: &str, suffix: &str) -> Option<&'a str> {
    let name = name.to_str()?;
    let id = name.strip_prefix(prefix)?.strip_suffix(suffix)?;
    valid_id(id).then_some(id)
}

/// `true` when `path` is still the directory entry for the open file.
fn same_entry(file: &File, path: &Path) -> io::Result<bool> {
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        let open_meta = file.metadata()?;
        let path_meta = match fs::symlink_metadata(path) {
            Ok(meta) if meta.is_file() => meta,
            Ok(_) => return Ok(false),
            Err(error) if missing(&error) => return Ok(false),
            Err(error) => return Err(error),
        };
        Ok(open_meta.dev() == path_meta.dev() && open_meta.ino() == path_meta.ino())
    }
    #[cfg(windows)]
    {
        use std::os::windows::{
            fs::{MetadataExt, OpenOptionsExt},
            io::AsRawHandle,
        };
        use windows_sys::Win32::Storage::FileSystem::{
            BY_HANDLE_FILE_INFORMATION, FILE_ATTRIBUTE_REPARSE_POINT, FILE_FLAG_OPEN_REPARSE_POINT,
            GetFileInformationByHandle,
        };
        let file_id = |handle: &File| -> io::Result<(u32, u32, u32)> {
            let mut info = BY_HANDLE_FILE_INFORMATION::default();
            // SAFETY: handle owns a live file handle and info is a writable output structure.
            if unsafe { GetFileInformationByHandle(handle.as_raw_handle(), &mut info) } == 0 {
                return Err(io::Error::last_os_error());
            }
            Ok((
                info.dwVolumeSerialNumber,
                info.nFileIndexHigh,
                info.nFileIndexLow,
            ))
        };
        let mut options = File::options();
        options
            .read(true)
            .custom_flags(FILE_FLAG_OPEN_REPARSE_POINT);
        let path_file = match options.open(path) {
            Ok(opened) => opened,
            Err(error) if gone(&error) => return Ok(false),
            Err(error) => return Err(error),
        };
        let path_meta = path_file.metadata()?;
        if !path_meta.is_file() || (path_meta.file_attributes() & FILE_ATTRIBUTE_REPARSE_POINT) != 0
        {
            return Ok(false);
        }
        Ok(file_id(file)? == file_id(&path_file)?)
    }
    #[cfg(not(any(unix, windows)))]
    {
        let _ = (file, path);
        Ok(false)
    }
}

fn exists(path: &Path) -> io::Result<bool> {
    match fs::symlink_metadata(path) {
        Ok(meta) => Ok(meta.is_file()),
        Err(error) if missing(&error) => Ok(false),
        Err(error) => Err(error),
    }
}

/// Unlink `path` while `file` refers to that directory entry.
/// A missing path is success: a concurrent sweeper already removed it.
fn unlink_if_same(file: &File, path: &Path) -> io::Result<bool> {
    if !same_entry(file, path)? {
        return Ok(false);
    }
    match fs::remove_file(path) {
        Ok(()) => Ok(true),
        Err(error) if gone(&error) => Ok(false),
        Err(error) => Err(error),
    }
}

/// Remove a marker whose owner is gone.
/// The shared lock stays held until this returns, which keeps the unlink on
/// the inode that was probed. `Ok(false)` means the name is gone or a live
/// owner still holds the exclusive lock.
fn reap_if_unlocked(path: &Path) -> io::Result<bool> {
    let file = match open_marker(path) {
        Ok(file) => file,
        Err(error) if gone(&error) => return Ok(false),
        Err(error) => return Err(error),
    };
    match file.try_lock_shared() {
        Ok(()) => unlink_if_same(&file, path),
        Err(TryLockError::WouldBlock) => Ok(false),
        Err(TryLockError::Error(error)) => Err(error),
    }
}

/// Remove a `.request` file when neither sibling name is present.
/// An in-progress registration still has `.pending` locked, or already has `.live`.
fn reap_orphan_request(path: &Path) -> io::Result<()> {
    let live = path.with_extension("live");
    let pending = path.with_extension("pending");
    if exists(&live)? {
        return Ok(());
    }
    if exists(&pending)? {
        let removed = reap_if_unlocked(&pending)?;
        if !removed && exists(&pending)? {
            return Ok(());
        }
    }
    // `persist` may have published `.live` after the check above.
    if exists(&live)? || exists(&pending)? {
        return Ok(());
    }
    let file = match open_marker(path) {
        Ok(file) => file,
        Err(error) if gone(&error) => return Ok(()),
        Err(error) => return Err(error),
    };
    if exists(&live)? || exists(&pending)? || !same_entry(&file, path)? {
        return Ok(());
    }
    match fs::remove_file(path) {
        Ok(()) => Ok(()),
        Err(error) if gone(&error) => Ok(()),
        Err(error) => Err(error),
    }
}

struct Markers {
    pending: Vec<PathBuf>,
    live: Vec<PathBuf>,
    request: Vec<PathBuf>,
}

fn list_markers(dir: &Path, prefix: &str) -> io::Result<Markers> {
    let mut markers = Markers {
        pending: Vec::new(),
        live: Vec::new(),
        request: Vec::new(),
    };
    for entry in fs::read_dir(dir)? {
        let entry = entry?;
        let name = entry.file_name();
        if marker_id(&name, prefix, ".pending").is_some() {
            markers.pending.push(entry.path());
        } else if marker_id(&name, prefix, ".live").is_some() {
            markers.live.push(entry.path());
        } else if marker_id(&name, prefix, ".request").is_some() {
            markers.request.push(entry.path());
        }
    }
    Ok(markers)
}

/// One directory pass. Dead markers are removed. Live locks are left untouched.
fn sweep_dead(dir: &Path, prefix: &str) -> io::Result<()> {
    let markers = list_markers(dir, prefix)?;
    for path in &markers.pending {
        reap_if_unlocked(path)?;
    }
    for path in &markers.live {
        reap_if_unlocked(path)?;
    }
    for path in &markers.request {
        reap_orphan_request(path)?;
    }
    Ok(())
}

#[derive(Debug)]
pub(crate) struct Registration {
    // Drop order is field order. Unlink both names before releasing the
    // exclusive lock on `live`, so a scanner never sees an unlocked `.live`.
    demand: NamedTempFile,
    live_path: TempPath,
    live: File,
}

impl Registration {
    pub fn new(db: &Path) -> StoreResult<Self> {
        let parent = db.parent().expect("absolute database path");
        let prefix = prefix(db)?;
        sweep_dead(parent, &prefix)?;
        for _ in 0..8 {
            if let Some(registration) = publish(parent, &prefix)? {
                debug_assert!(
                    registration
                        .path()
                        .file_name()
                        .and_then(OsStr::to_str)
                        .and_then(|name| name.strip_prefix(&prefix))
                        .and_then(|name| name.strip_suffix(".live"))
                        .is_some_and(valid_id)
                );
                return Ok(registration);
            }
        }
        Err(io::Error::new(
            io::ErrorKind::AlreadyExists,
            "could not publish read-count registration",
        )
        .into())
    }

    pub fn path(&self) -> &Path {
        &self.live_path
    }

    pub fn requested(&self) -> io::Result<bool> {
        match self.demand.as_file().try_lock() {
            Ok(()) => {
                self.demand.as_file().unlock()?;
                Ok(false)
            }
            Err(TryLockError::WouldBlock) => Ok(true),
            Err(TryLockError::Error(error)) => Err(error),
        }
    }

    // Publish the start before detaching any read deltas. A reporter arriving
    // during a flush then knows to wait for the following complete flush.
    pub fn begin(&self) -> io::Result<Option<u64>> {
        if !self.requested()? {
            return Ok(None);
        }
        let odd = self.live.metadata()?.len() | 1;
        self.live.set_len(odd)?;
        Ok(Some(odd + 1))
    }

    pub fn acknowledge(&self, completed: u64) -> io::Result<()> {
        self.live.set_len(completed)
    }
}

/// Publish one registration, or `Ok(None)` when a sweeper won the race.
fn publish(parent: &Path, prefix: &str) -> io::Result<Option<Registration>> {
    let pending = tempfile::Builder::new()
        .prefix(prefix)
        .rand_bytes(16)
        .suffix(".pending")
        .tempfile_in(parent)?;
    pending.as_file().lock()?;
    if !same_entry(pending.as_file(), pending.path())? {
        return Ok(None);
    }
    let pending_path = pending.path().to_path_buf();
    let request_path = pending_path.with_extension("request");
    let live_path = pending_path.with_extension("live");
    let demand = match create_private_file(&request_path) {
        Ok(file) => NamedTempFile::from_parts(file, TempPath::from_path(&request_path)),
        Err(error) if error.kind() == io::ErrorKind::AlreadyExists => return Ok(None),
        Err(error) => return Err(error),
    };
    match pending.persist_noclobber(&live_path) {
        Ok(live) => Ok(Some(Registration {
            demand,
            live_path: TempPath::from_path(live_path),
            live,
        })),
        // AlreadyExists: the live name collided. NotFound: the pending name
        // disappeared. Both names are removed when `demand` and `pending` drop.
        Err(persist)
            if matches!(
                persist.error.kind(),
                io::ErrorKind::AlreadyExists | io::ErrorKind::NotFound
            ) =>
        {
            Ok(None)
        }
        Err(persist) => Err(persist.error),
    }
}

fn open_marker(path: &Path) -> io::Result<File> {
    let mut options = File::options();
    options.read(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        options.custom_flags(
            (rustix::fs::OFlags::NOFOLLOW | rustix::fs::OFlags::NONBLOCK).bits() as i32,
        );
    }
    #[cfg(windows)]
    {
        use std::os::windows::fs::OpenOptionsExt;
        options.custom_flags(windows_sys::Win32::Storage::FileSystem::FILE_FLAG_OPEN_REPARSE_POINT);
    }
    let f = options.open(path)?;
    let meta = f.metadata()?;
    #[cfg(windows)]
    {
        use std::os::windows::fs::MetadataExt;
        if meta.file_attributes()
            & windows_sys::Win32::Storage::FileSystem::FILE_ATTRIBUTE_REPARSE_POINT
            != 0
        {
            return Err(io::Error::other("invalid read-count registration"));
        }
    }
    if !meta.is_file() {
        return Err(io::Error::other("invalid read-count registration"));
    }
    Ok(f)
}

struct Request {
    live: File,
    live_path: PathBuf,
    demand: File,
    target: u64,
}

impl Request {
    fn start(path: PathBuf) -> io::Result<Self> {
        let live = open_marker(&path)?;
        let demand = open_marker(&path.with_extension("request"))?;
        demand.lock_shared()?;
        let generation = live.metadata()?.len();
        Ok(Self {
            live,
            live_path: path,
            demand,
            target: generation.div_ceil(2) * 2 + 2,
        })
    }

    fn reap_abandoned(&self) -> io::Result<()> {
        unlink_if_same(&self.live, &self.live_path)?;
        let request = self.live_path.with_extension("request");
        if !exists(&request.with_extension("live"))? && !exists(&request.with_extension("pending"))?
        {
            unlink_if_same(&self.demand, &request)?;
        }
        Ok(())
    }

    fn complete(&self) -> io::Result<bool> {
        let flushed = self.live.metadata()?.len() >= self.target;
        match self.live.try_lock_shared() {
            // The registration holds this lock until drop unlinks both names.
            // A killed process never runs that drop: the kernel releases the
            // lock and leaves the files, so a free lock is also removed here.
            Ok(()) => {
                let reaped = self.reap_abandoned();
                let unlocked = self.live.unlock();
                reaped?;
                unlocked?;
                Ok(true)
            }
            Err(TryLockError::WouldBlock) => Ok(flushed),
            Err(TryLockError::Error(error)) => Err(error),
        }
    }
}

pub(crate) fn synchronize(
    db: Option<&Path>,
    own: Option<&Path>,
    cancelled: impl Fn() -> bool,
) -> StoreResult<()> {
    let Some(db) = db else {
        return Ok(());
    };
    if !db.try_exists()? {
        return Ok(());
    }
    let parent = db.parent().expect("absolute database path");
    let prefix = prefix(db)?;
    sweep_dead(parent, &prefix)?;
    let mut requests = Vec::new();
    for entry in fs::read_dir(parent)? {
        let entry = entry?;
        let name = entry.file_name();
        if marker_id(&name, &prefix, ".live").is_none() || own == Some(entry.path().as_path()) {
            continue;
        }
        match Request::start(entry.path()) {
            Ok(request) => requests.push(request),
            Err(error) if gone(&error) => (),
            Err(error) => return Err(error.into()),
        }
    }
    let deadline = Instant::now() + Duration::from_secs(30);
    while !requests.is_empty() {
        let mut index = 0;
        while index < requests.len() {
            if requests[index].complete()? {
                requests.swap_remove(index);
            } else {
                index += 1;
            }
        }
        if !requests.is_empty() {
            if cancelled() {
                return Err(StoreError::deadline_exceeded("request cancelled"));
            }
            if Instant::now() >= deadline {
                return Err(StoreError::busy(
                    "timed out waiting for MCP read counts to flush",
                ));
            }
            std::thread::sleep(Duration::from_millis(20));
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::{mem, sync::mpsc, thread, time::Instant};

    struct Release(mpsc::Sender<()>);
    impl Drop for Release {
        fn drop(&mut self) {
            let _ = self.0.send(());
        }
    }

    fn database() -> (tempfile::TempDir, PathBuf) {
        let dir = tempfile::tempdir().unwrap();
        let db = dir.path().join("memory.db");
        File::create(&db).unwrap();
        (dir, db)
    }

    fn plant(dir: &Path, prefix: &str, id: &str) -> (PathBuf, PathBuf) {
        let live = dir.join(format!("{prefix}{id}.live"));
        let request = dir.join(format!("{prefix}{id}.request"));
        File::create(&live).unwrap();
        File::create(&request).unwrap();
        (live, request)
    }

    #[test]
    fn reporter_arriving_during_flush_waits_for_the_next_batch() {
        let dir = tempfile::tempdir().unwrap();
        let server = Registration::new(&dir.path().join("db")).unwrap();
        let early = Request::start(server.path().into()).unwrap();
        let first = server.begin().unwrap().unwrap();
        let late = Request::start(server.path().into()).unwrap();
        server.acknowledge(first).unwrap();
        assert!(early.complete().unwrap());
        assert!(!late.complete().unwrap());
        server
            .acknowledge(server.begin().unwrap().unwrap())
            .unwrap();
        assert!(late.complete().unwrap());
        assert!(server.path().exists());
        assert!(server.path().with_extension("request").exists());
    }

    #[test]
    fn synchronize_removes_a_registration_abandoned_without_drop() {
        let (dir, db) = database();
        let server = Registration::new(&db).unwrap();
        let Registration {
            demand,
            live_path,
            live,
        } = server;
        let live_name = live_path.to_path_buf();
        let request_name = demand.path().to_path_buf();
        // A killed process closes its descriptors and leaves the names behind.
        drop(live);
        mem::forget(live_path);
        mem::forget(demand);
        assert!(live_name.exists());
        assert!(request_name.exists());

        let started = Instant::now();
        synchronize(Some(&db), None, || false).unwrap();
        assert!(started.elapsed() < Duration::from_secs(2));
        assert!(!live_name.exists());
        assert!(!request_name.exists());
        synchronize(Some(&db), None, || false).unwrap();
        let _ = dir;
    }

    #[test]
    fn synchronize_removes_an_orphan_request() {
        let (dir, db) = database();
        let marker_prefix = prefix(&db).unwrap();
        let request = dir
            .path()
            .join(format!("{marker_prefix}abcdefghijklmnop.request"));
        File::create(&request).unwrap();
        synchronize(Some(&db), None, || false).unwrap();
        assert!(!request.exists());
    }

    #[test]
    fn synchronize_keeps_an_in_progress_request_and_removes_it_after_abandon() {
        let (dir, db) = database();
        let marker_prefix = prefix(&db).unwrap();
        let pending = tempfile::Builder::new()
            .prefix(&marker_prefix)
            .rand_bytes(16)
            .suffix(".pending")
            .tempfile_in(dir.path())
            .unwrap();
        pending.as_file().lock().unwrap();
        let request = pending.path().with_extension("request");
        let _request_file = File::create(&request).unwrap();
        synchronize(Some(&db), None, || false).unwrap();
        assert!(pending.path().exists(), "locked pending file");
        assert!(request.exists(), "request published before .live");

        let pending_path = pending.path().to_path_buf();
        drop(pending);
        assert!(!pending_path.exists());
        synchronize(Some(&db), None, || false).unwrap();
        assert!(!request.exists());
    }

    #[test]
    fn new_registration_sweeps_dead_markers() {
        let (dir, db) = database();
        let marker_prefix = prefix(&db).unwrap();
        let (live, request) = plant(dir.path(), &marker_prefix, "dead000000000001");
        let orphan = dir
            .path()
            .join(format!("{marker_prefix}orphan0000000001.request"));
        File::create(&orphan).unwrap();

        let server = Registration::new(&db).unwrap();
        assert!(!live.exists());
        assert!(!request.exists());
        assert!(!orphan.exists());
        assert!(server.path().exists());
        assert!(server.path().with_extension("request").exists());
        let server_live = server.path().to_path_buf();
        let server_request = server_live.with_extension("request");
        drop(server);
        assert!(!server_live.exists());
        assert!(!server_request.exists());
    }

    #[test]
    fn synchronize_flushes_a_live_server_and_removes_dead_markers() {
        let (dir, db) = database();
        let marker_prefix = prefix(&db).unwrap();
        let server = Registration::new(&db).unwrap();
        let server_live = server.path().to_path_buf();
        let server_request = server_live.with_extension("request");
        let dead: Vec<_> = (0..64)
            .map(|index| plant(dir.path(), &marker_prefix, &format!("{index:016x}")))
            .collect();
        let (release_tx, release_rx) = mpsc::channel();

        thread::scope(|scope| {
            let _release = Release(release_tx);
            scope.spawn(move || {
                let started = Instant::now();
                while !server.requested().unwrap() {
                    assert!(
                        started.elapsed() < Duration::from_secs(5),
                        "live server was not asked to flush"
                    );
                    thread::sleep(Duration::from_millis(5));
                }
                let completed = server.begin().unwrap().unwrap();
                server.acknowledge(completed).unwrap();
                let _ = release_rx.recv();
            });
            let started = Instant::now();
            synchronize(Some(&db), None, || false).unwrap();
            assert!(started.elapsed() < Duration::from_secs(2));
            assert!(server_live.exists());
            assert!(server_request.exists());
            for (live, request) in &dead {
                assert!(!live.exists());
                assert!(!request.exists());
            }
        });
    }

    #[test]
    fn concurrent_synchronize_removes_dead_markers_without_not_found() {
        let (dir, db) = database();
        let marker_prefix = prefix(&db).unwrap();
        let dead: Vec<_> = (0..32)
            .map(|index| plant(dir.path(), &marker_prefix, &format!("c{index:015x}")))
            .collect();
        let db = &db;
        thread::scope(|scope| {
            for _ in 0..8 {
                scope.spawn(|| synchronize(Some(db), None, || false).unwrap());
            }
        });
        for (live, request) in &dead {
            assert!(!live.exists());
            assert!(!request.exists());
        }
        let names: Vec<_> = fs::read_dir(dir.path())
            .unwrap()
            .map(|entry| entry.unwrap().file_name().to_string_lossy().into_owned())
            .collect();
        assert_eq!(names, vec!["memory.db".to_string()]);
    }
}
