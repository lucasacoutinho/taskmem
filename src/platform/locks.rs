use std::{fs::File, io};

pub fn arena_supported() -> bool {
    cfg!(unix)
}

/// Owns an independently opened file description for the lifetime of the lock.
pub struct ExclusiveFile {
    file: File,
    #[cfg(feature = "failpoints")]
    _released: crate::platform::failpoints::Released,
}

impl ExclusiveFile {
    pub fn lock(file: File) -> io::Result<Self> {
        #[cfg(unix)]
        {
            use rustix::fs::{FlockOperation, flock};
            #[cfg(feature = "failpoints")]
            let identity = {
                use std::os::unix::fs::MetadataExt;
                let meta = file.metadata()?;
                serde_json::json!({"dev":meta.dev(),"ino":meta.ino()})
            };
            loop {
                #[cfg(feature = "failpoints")]
                crate::platform::failpoints::lock("arena_lock_attempt", &identity)?;
                match flock(&file, FlockOperation::LockExclusive) {
                    Ok(()) => {
                        #[cfg(feature = "failpoints")]
                        crate::platform::failpoints::lock("arena_lock_acquired", &identity)?;
                        return Ok(Self {
                            file,
                            #[cfg(feature = "failpoints")]
                            _released: crate::platform::failpoints::Released(
                                "arena_lock_released",
                                identity,
                            ),
                        });
                    }
                    Err(rustix::io::Errno::INTR) => continue,
                    Err(e) => return Err(e.into()),
                }
            }
        }
        #[cfg(not(unix))]
        {
            drop(file);
            Err(io::Error::new(
                io::ErrorKind::Unsupported,
                "POSIX arena locks unavailable",
            ))
        }
    }
    pub fn file(&self) -> &File {
        &self.file
    }
}
