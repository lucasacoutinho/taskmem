//! A report can request a flush from every resident MCP server using its database.
//! The two temporary files carry only advisory locks and a flush generation.
use crate::{
    domain::{StoreError, StoreResult},
    features::digest::sha256_hex,
    storage::io::filesystem::create_private_file,
};
use std::{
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

#[derive(Debug)]
pub(crate) struct Registration {
    live: File,
    live_path: TempPath,
    demand: NamedTempFile,
}

impl Registration {
    pub fn new(db: &Path) -> StoreResult<Self> {
        let demand = tempfile::Builder::new()
            .prefix(&prefix(db)?)
            .rand_bytes(16)
            .suffix(".request")
            .tempfile_in(db.parent().expect("absolute database path"))?;
        let path = demand.path().with_extension("live");
        let live = create_private_file(&path)?;
        let live_path = TempPath::from_path(path);
        live.lock()?;
        Ok(Self {
            live,
            live_path,
            demand,
        })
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
            Err(TryLockError::Error(e)) => Err(e),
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
    _demand: File,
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
            _demand: demand,
            target: generation.div_ceil(2) * 2 + 2,
        })
    }
    fn complete(&self) -> io::Result<bool> {
        if self.live.metadata()?.len() >= self.target {
            return Ok(true);
        }
        match self.live.try_lock_shared() {
            // Shutdown releases this lock after the last writer transaction.
            Ok(()) => {
                self.live.unlock()?;
                Ok(true)
            }
            Err(TryLockError::WouldBlock) => Ok(false),
            Err(TryLockError::Error(e)) => Err(e),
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
    let prefix = prefix(db)?;
    let mut requests = Vec::new();
    for entry in fs::read_dir(db.parent().expect("absolute database path"))? {
        let entry = entry?;
        let name = entry.file_name();
        let Some(id) = name
            .to_str()
            .and_then(|s| s.strip_prefix(&prefix))
            .and_then(|s| s.strip_suffix(".live"))
        else {
            continue;
        };
        if id.len() != 16
            || !id.bytes().all(|b| b.is_ascii_alphanumeric())
            || own == Some(entry.path().as_path())
        {
            continue;
        }
        match Request::start(entry.path()) {
            Ok(request) => requests.push(request),
            Err(e) if e.kind() == io::ErrorKind::NotFound => (),
            Err(e) => return Err(e.into()),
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
    }
}
