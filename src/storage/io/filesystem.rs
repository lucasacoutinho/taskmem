use std::{
    ffi::{OsStr, OsString},
    fs::File,
    io::{self, Write},
    path::{Component, Path},
    sync::atomic::{AtomicU64, Ordering},
};

/// A pinned sidecar directory opened from the database's trusted parent.
pub struct SidecarDir {
    directory: File,
}

/// Return true when `meta` describes a symlink or Windows reparse point.
pub(crate) fn is_symlink_or_reparse(meta: &std::fs::Metadata) -> bool {
    #[cfg(windows)]
    {
        use std::os::windows::fs::MetadataExt;
        if meta.file_attributes()
            & windows_sys::Win32::Storage::FileSystem::FILE_ATTRIBUTE_REPARSE_POINT
            != 0
        {
            return true;
        }
    }
    meta.file_type().is_symlink()
}

/// Create an exclusive, owner-only destination for a database or snapshot file.
pub fn create_private_file(path: &Path) -> io::Result<File> {
    let mut options = File::options();
    options.read(true).write(true).create_new(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        options.mode(0o600);
    }
    options.open(path)
}

fn invalid_name() -> io::Error {
    io::Error::new(io::ErrorKind::InvalidInput, "invalid sidecar leaf")
}
fn check_leaf(name: &str) -> io::Result<()> {
    if name.is_empty()
        || name.contains(['/', '\\', ':', '\0'])
        || name.contains("..")
        || name.starts_with('.')
        || !matches!(
            Path::new(name).components().collect::<Vec<_>>().as_slice(),
            [Component::Normal(_)]
        )
    {
        return Err(invalid_name());
    }
    #[cfg(windows)]
    {
        let stem = name.split('.').next().unwrap().to_ascii_uppercase();
        if name.ends_with([' ', '.'])
            || matches!(
                stem.as_str(),
                "CON" | "PRN" | "AUX" | "NUL" | "CONIN$" | "CONOUT$"
            )
            || matches!(
                stem.strip_prefix("COM")
                    .or_else(|| stem.strip_prefix("LPT")),
                Some("1" | "2" | "3" | "4" | "5" | "6" | "7" | "8" | "9" | "¹" | "²" | "³")
            )
        {
            return Err(invalid_name());
        }
    }
    Ok(())
}

impl SidecarDir {
    pub fn open(db_path: &Path, create: bool) -> io::Result<Self> {
        let parent = db_path
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or(Path::new("."));
        let mut leaf = OsString::from(db_path.file_name().ok_or_else(invalid_name)?);
        leaf.push(".sidecars");
        #[cfg(unix)]
        {
            use rustix::fs::{Mode, OFlags, mkdirat, open, openat};
            let flags = OFlags::RDONLY | OFlags::DIRECTORY | OFlags::NOFOLLOW | OFlags::CLOEXEC;
            let base = open(parent, flags, Mode::empty())?;
            if create {
                match mkdirat(&base, &leaf, Mode::RWXU) {
                    Ok(()) | Err(rustix::io::Errno::EXIST) => (),
                    Err(e) => return Err(e.into()),
                }
            }
            let directory = File::from(openat(&base, &leaf, flags, Mode::empty())?);
            if create {
                rustix::fs::fsync(&base)?;
            }
            Ok(Self { directory })
        }
        #[cfg(windows)]
        {
            use std::os::windows::fs::{MetadataExt, OpenOptionsExt};
            use windows_sys::Win32::Storage::FileSystem::*;
            let base = File::options()
                .read(true)
                .write(create)
                .custom_flags(FILE_FLAG_BACKUP_SEMANTICS | FILE_FLAG_OPEN_REPARSE_POINT)
                .open(parent)?;
            let meta = base.metadata()?;
            if !meta.is_dir() || meta.file_attributes() & FILE_ATTRIBUTE_REPARSE_POINT != 0 {
                return Err(invalid_name());
            }
            let directory = win::open_relative(&base, &leaf, true, create, create, false)?;
            if create {
                base.sync_all()?;
            }
            Ok(Self { directory })
        }
    }

    fn open_file(
        &self,
        name: &OsStr,
        write: bool,
        create: bool,
        exclusive: bool,
    ) -> io::Result<File> {
        #[cfg(unix)]
        let file = {
            use rustix::fs::{Mode, OFlags, openat};
            let mut flags = if write { OFlags::RDWR } else { OFlags::RDONLY };
            flags |= OFlags::NOFOLLOW | OFlags::CLOEXEC | OFlags::NONBLOCK;
            if create {
                flags |= OFlags::CREATE;
            }
            if exclusive {
                flags |= OFlags::EXCL;
            }
            File::from(openat(
                &self.directory,
                name,
                flags,
                Mode::RUSR | Mode::WUSR,
            )?)
        };
        #[cfg(windows)]
        let file = win::open_relative(&self.directory, name, false, write, create, exclusive)?;
        if !file.metadata()?.is_file() {
            return Err(invalid_name());
        }
        Ok(file)
    }

    pub fn file(&self, name: &str, write: bool, create: bool) -> io::Result<File> {
        check_leaf(name)?;
        self.open_file(OsStr::new(name), write, create, false)
    }
    pub fn sync(&self) -> io::Result<()> {
        #[cfg(unix)]
        {
            self.directory.sync_all()
        }
        #[cfg(windows)]
        {
            win::sync_directory(&self.directory)
        }
    }
    pub fn stage(&self, name: &str, data: &[u8]) -> io::Result<StagedFile<'_>> {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        check_leaf(name)?;
        loop {
            let temp = format!(
                ".tm-stage-{}-{}",
                std::process::id(),
                NEXT.fetch_add(1, Ordering::Relaxed)
            );
            let file = match self.open_file(OsStr::new(&temp), true, true, true) {
                Err(e) if e.kind() == io::ErrorKind::AlreadyExists => continue,
                result => result?,
            };
            let mut stage = StagedFile {
                dir: self,
                state: Pending {
                    inner: Some(PendingInner {
                        #[cfg(unix)]
                        dir: self,
                        file,
                        #[cfg(unix)]
                        temp,
                        name: name.to_owned(),
                        #[cfg(not(unix))]
                        _marker: std::marker::PhantomData,
                    }),
                },
            };
            stage.state.file_mut().write_all(data)?;
            stage.state.file_mut().sync_data()?;
            self.sync()?;
            return Ok(stage);
        }
    }
}

struct PendingInner<'a> {
    #[cfg(unix)]
    dir: &'a SidecarDir,
    file: File,
    #[cfg(unix)]
    temp: String,
    name: String,
    #[cfg(not(unix))]
    _marker: std::marker::PhantomData<&'a SidecarDir>,
}

/// Unrenamed staging file that unlinks itself automatically on drop.
pub struct Pending<'a> {
    inner: Option<PendingInner<'a>>,
}

impl Pending<'_> {
    fn file_mut(&mut self) -> &mut File {
        &mut self.inner.as_mut().expect("pending file active").file
    }
}

impl Drop for Pending<'_> {
    fn drop(&mut self) {
        if let Some(inner) = self.inner.take() {
            #[cfg(unix)]
            let _ = rustix::fs::unlinkat(
                &inner.dir.directory,
                inner.temp.as_str(),
                rustix::fs::AtFlags::empty(),
            );
            #[cfg(windows)]
            win::delete_on_close(&inner.file);
        }
    }
}

/// Marker state for a staging file that has already been atomically renamed.
pub struct Published;

/// Typestate handle for an atomic sidecar file publication (`Pending -> Published`).
pub struct StagedFile<'a, S = Pending<'a>> {
    dir: &'a SidecarDir,
    #[allow(dead_code)]
    state: S,
}

impl<'a> StagedFile<'a, Pending<'a>> {
    /// Atomically rename the staged file into place and disarm drop cleanup.
    fn rename(mut self) -> io::Result<StagedFile<'a, Published>> {
        let dir = self.dir;
        #[cfg(feature = "failpoints")]
        crate::platform::failpoints::stop("index_before_rename")?;
        {
            let inner = self.state.inner.as_ref().expect("pending file active");
            #[cfg(unix)]
            rustix::fs::renameat(
                &dir.directory,
                inner.temp.as_str(),
                &dir.directory,
                inner.name.as_str(),
            )?;
            #[cfg(windows)]
            win::rename(&inner.file, &dir.directory, &inner.name)?;
        }
        // Ownership of the target name has transferred; disarm pending unlink cleanup
        // and drop the file handle cleanly.
        drop(self.state.inner.take());
        #[cfg(feature = "failpoints")]
        crate::platform::failpoints::stop("index_after_rename")?;
        Ok(StagedFile {
            dir,
            state: Published,
        })
    }

    pub fn publish(self) -> io::Result<()> {
        let published = self.rename()?;
        published.sync_dir()
    }
}

impl StagedFile<'_, Published> {
    fn sync_dir(self) -> io::Result<()> {
        self.dir.sync()
    }
}

pub fn read_at(file: &File, mut offset: u64, mut data: &mut [u8]) -> io::Result<usize> {
    let len = data.len();
    while !data.is_empty() {
        #[cfg(unix)]
        let result = rustix::io::pread(file, &mut *data, offset).map_err(io::Error::from);
        #[cfg(windows)]
        let result = std::os::windows::fs::FileExt::seek_read(file, data, offset);
        let n = match result {
            Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
            other => other?,
        };
        if n == 0 {
            break;
        }
        offset = offset.checked_add(n as u64).ok_or_else(invalid_name)?;
        data = &mut data[n..];
    }
    Ok(len - data.len())
}
pub(crate) fn write_at(file: &File, offset: u64, data: &[u8]) -> io::Result<usize> {
    #[cfg(unix)]
    {
        rustix::io::pwrite(file, data, offset).map_err(io::Error::from)
    }
    #[cfg(windows)]
    {
        std::os::windows::fs::FileExt::seek_write(file, data, offset)
    }
}

pub fn write_all_at(file: &File, offset: u64, data: &[u8]) -> io::Result<()> {
    complete_write_at(offset, data, |pos, bytes| write_at(file, pos, bytes))
}

pub(crate) fn complete_write_at(
    mut offset: u64,
    mut data: &[u8],
    mut write: impl FnMut(u64, &[u8]) -> io::Result<usize>,
) -> io::Result<()> {
    while !data.is_empty() {
        let n = match write(offset, data) {
            Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
            other => other?,
        };
        if n == 0 {
            return Err(io::ErrorKind::WriteZero.into());
        }
        offset = offset.checked_add(n as u64).ok_or_else(invalid_name)?;
        data = &data[n..];
    }
    Ok(())
}

#[cfg(windows)]
mod win {
    use super::*;
    use std::{
        ffi::c_void,
        mem::{offset_of, size_of},
        os::windows::{
            ffi::OsStrExt,
            fs::MetadataExt,
            io::{AsRawHandle, FromRawHandle},
        },
        ptr,
    };
    use windows_sys::Win32::{
        Foundation::{
            GENERIC_READ, GENERIC_WRITE, HANDLE, NTSTATUS, RtlNtStatusToDosError, UNICODE_STRING,
        },
        Storage::FileSystem::*,
        System::IO::IO_STATUS_BLOCK,
    };

    // These two NT calls accept a directory handle as the name-resolution
    // root. The Win32 CreateFileW/MoveFileExW wrappers accept only paths.
    #[repr(C)]
    struct Attributes {
        length: u32,
        root: HANDLE,
        name: *const UNICODE_STRING,
        flags: u32,
        security: *const c_void,
        qos: *const c_void,
    }
    #[link(name = "ntdll")]
    unsafe extern "system" {
        fn NtCreateFile(
            handle: *mut HANDLE,
            access: u32,
            attributes: *const Attributes,
            status: *mut IO_STATUS_BLOCK,
            allocation: *const i64,
            file_attributes: u32,
            sharing: u32,
            disposition: u32,
            options: u32,
            ea: *const c_void,
            ea_length: u32,
        ) -> NTSTATUS;
        fn NtSetInformationFile(
            handle: HANDLE,
            status: *mut IO_STATUS_BLOCK,
            info: *const c_void,
            length: u32,
            class: i32,
        ) -> NTSTATUS;
    }
    fn check(status: NTSTATUS) -> io::Result<()> {
        if status >= 0 {
            Ok(())
        } else {
            Err(io::Error::from_raw_os_error(
                unsafe { RtlNtStatusToDosError(status) } as i32,
            ))
        }
    }
    pub(super) fn open_relative(
        dir: &File,
        leaf: &OsStr,
        directory: bool,
        write: bool,
        create: bool,
        exclusive: bool,
    ) -> io::Result<File> {
        const FILE_DIRECTORY_FILE: u32 = 1;
        const FILE_NON_DIRECTORY_FILE: u32 = 64;
        const FILE_SYNCHRONOUS_IO_NONALERT: u32 = 32;
        const FILE_OPEN_REPARSE_POINT: u32 = 0x200000;
        const OBJ_CASE_INSENSITIVE: u32 = 64;
        let mut utf16 = leaf.encode_wide().collect::<Vec<_>>();
        let bytes = u16::try_from(utf16.len().checked_mul(2).ok_or_else(invalid_name)?)
            .map_err(|_| invalid_name())?;
        let name = UNICODE_STRING {
            Length: bytes,
            MaximumLength: bytes,
            Buffer: utf16.as_mut_ptr(),
        };
        let attr = Attributes {
            length: size_of::<Attributes>() as u32,
            root: dir.as_raw_handle(),
            name: &name,
            flags: OBJ_CASE_INSENSITIVE,
            security: ptr::null(),
            qos: ptr::null(),
        };
        let mut ios = IO_STATUS_BLOCK::default();
        let mut handle = ptr::null_mut();
        let mut access = GENERIC_READ | SYNCHRONIZE;
        if write {
            access |= GENERIC_WRITE;
        }
        if exclusive {
            access |= DELETE;
        }
        let sharing = if exclusive {
            FILE_SHARE_READ
        } else {
            FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE
        };
        let disposition = if exclusive {
            2 /* FILE_CREATE */
        } else if create {
            3 /* FILE_OPEN_IF */
        } else {
            1 /* FILE_OPEN */
        };
        let options = FILE_OPEN_REPARSE_POINT
            | FILE_SYNCHRONOUS_IO_NONALERT
            | if directory {
                FILE_DIRECTORY_FILE
            } else {
                FILE_NON_DIRECTORY_FILE
            };
        // The synchronous handle, counted UTF-16 buffer and output storage
        // all remain live until the call returns. No intermediate component
        // of the relative name is accepted by the caller.
        check(unsafe {
            NtCreateFile(
                &mut handle,
                access,
                &attr,
                &mut ios,
                ptr::null(),
                FILE_ATTRIBUTE_NORMAL,
                sharing,
                disposition,
                options,
                ptr::null(),
                0,
            )
        })?;
        let file = unsafe { File::from_raw_handle(handle) };
        let meta = file.metadata()?;
        if meta.file_attributes() & FILE_ATTRIBUTE_REPARSE_POINT != 0 || meta.is_dir() != directory
        {
            return Err(invalid_name());
        }
        Ok(file)
    }
    pub(super) fn sync_directory(dir: &File) -> io::Result<()> {
        // FlushFileBuffers needs write access. ReOpenFile refuses handles from
        // NtCreateFile, so open the same directory object again through an
        // empty name relative to the pinned handle, with write access.
        open_relative(dir, OsStr::new(""), true, true, false, false)?.sync_all()
    }
    pub(super) fn rename(file: &File, dir: &File, leaf: &str) -> io::Result<()> {
        let name: Vec<u16> = leaf.encode_utf16().collect();
        let base = offset_of!(FILE_RENAME_INFO, FileName);
        let size = base
            .checked_add(name.len().checked_mul(2).ok_or_else(invalid_name)?)
            .ok_or_else(invalid_name)?;
        let length = u32::try_from(size).map_err(|_| invalid_name())?;
        // The trailing array starts before the struct's tail padding.
        let mut buffer = vec![
            0usize;
            size.max(size_of::<FILE_RENAME_INFO>())
                .div_ceil(size_of::<usize>())
        ];
        let info = buffer.as_mut_ptr().cast::<FILE_RENAME_INFO>();
        let mut ios = IO_STATUS_BLOCK::default();
        unsafe {
            (*info).Anonymous.ReplaceIfExists = true;
            (*info).RootDirectory = dir.as_raw_handle();
            (*info).FileNameLength = (name.len() * 2) as u32;
            ptr::copy_nonoverlapping(
                name.as_ptr(),
                (&raw mut (*info).FileName).cast::<u16>(),
                name.len(),
            );
            check(NtSetInformationFile(
                file.as_raw_handle(),
                &mut ios,
                info.cast(),
                length,
                10, /* FileRenameInformation */
            ))
        }
    }
    pub(super) fn delete_on_close(file: &File) {
        let info = FILE_DISPOSITION_INFO { DeleteFile: true };
        unsafe {
            SetFileInformationByHandle(
                file.as_raw_handle(),
                FileDispositionInfo,
                (&raw const info).cast(),
                size_of::<FILE_DISPOSITION_INFO>() as u32,
            );
        }
    }
}
