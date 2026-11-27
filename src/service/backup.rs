//! Coordinated SQLite and register snapshots. A manifest binds both the raw
//! files and their independently reconstructed logical contents.
use super::Store;
use crate::{
    domain::{StoreError, StoreResult},
    features::digest::sha256_hex,
    platform::locks::ExclusiveFile,
    storage::{
        arena,
        io::{
            filesystem::SidecarDir,
            sqlite::{self, OpenMode},
        },
    },
};
use rusqlite::Connection;
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs::{self, File},
    io::{self, Read, Write},
    path::{Component, Path, PathBuf},
};

const DB: &str = "taskmem.sqlite3";
const SIDECARS: &str = "taskmem.sqlite3.sidecars";
const MANIFEST: &str = "manifest.json";
#[derive(Serialize, Deserialize, Debug, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
struct Entry {
    path: String,
    bytes: u64,
    sha256: String,
}
#[derive(Serialize, Deserialize, Debug, PartialEq, Eq)]
#[serde(tag = "backend", rename_all = "lowercase", deny_unknown_fields)]
enum Location {
    Sql {
        #[serde(deserialize_with = "Deserialize::deserialize")]
        last_request: Option<String>,
    },
    Arena {
        slot: u64,
        last_request_prefix: String,
    },
}
#[derive(Serialize, Deserialize, Debug, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
struct ActiveModel {
    namespace: String,
    name: String,
    family: String,
    version: u64,
    payload_bits: u32,
    payload_sha256: String,
    state: Location,
}
#[derive(Serialize, Deserialize, Debug)]
#[serde(deny_unknown_fields)]
struct Manifest {
    format: String,
    version: u32,
    files: Vec<Entry>,
    source_events: u64,
    source_export_sha256: String,
    models: Vec<ActiveModel>,
}

fn invalid(msg: &str) -> StoreError {
    StoreError::record(msg)
}
fn sidecars(path: &Path) -> PathBuf {
    let mut p = path.as_os_str().to_owned();
    p.push(".sidecars");
    p.into()
}
fn lower_hex(s: &str, len: usize) -> bool {
    s.len() == len
        && s.bytes()
            .all(|c| c.is_ascii_digit() || (b'a'..=b'f').contains(&c))
}
fn source_export(c: &Connection) -> StoreResult<(u64, String)> {
    let mut stmt=c.prepare("SELECT e.namespace,e.id,e.seq,e.text,e.kind,e.fact_key,e.source,e.tags,e.pinned,e.event_time,e.created_at,e.supersedes,(e.kind!='fact' OR f.event_id IS e.id)
        FROM events e
        LEFT JOIN facts f ON e.namespace=f.namespace AND e.fact_key=f.fact_key
        ORDER BY e.namespace,e.seq")?;
    let mut rows = stmt.query([])?;
    let mut h = Sha256::new();
    let mut n = 0;
    while let Some(r) = rows.next()? {
        let row = json!([
            r.get::<_, String>(0)?,
            r.get::<_, i64>(1)?,
            r.get::<_, i64>(2)?,
            r.get::<_, String>(3)?,
            r.get::<_, String>(4)?,
            r.get::<_, Option<String>>(5)?,
            r.get::<_, Option<String>>(6)?,
            serde_json::from_str::<Vec<String>>(&r.get::<_, String>(7)?)?,
            r.get::<_, bool>(8)?,
            format!("{:016x}", r.get::<_, f64>(9)?.to_bits()),
            format!("{:016x}", r.get::<_, f64>(10)?.to_bits()),
            r.get::<_, Option<i64>>(11)?,
            r.get::<_, bool>(12)?
        ]);
        serde_json::to_writer(&mut h, &row)?;
        h.update(b"\n");
        n += 1;
    }
    Ok((n, hex::encode(h.finalize())))
}
fn arena_names(c: &Connection) -> StoreResult<BTreeMap<String, String>> {
    let mut names = BTreeMap::new();
    for ns in c
        .prepare("SELECT DISTINCT namespace FROM finite_models WHERE slot_index IS NOT NULL")?
        .query_map([], |r| r.get::<_, String>(0))?
    {
        arena::ensure_supported()?;
        let ns = ns?;
        if names.insert(arena::filename(&ns), ns).is_some() {
            return Err(invalid("namespace arena path collision"));
        }
    }
    Ok(names)
}
#[derive(Default)]
struct Locks(BTreeMap<String, ExclusiveFile>);

impl Drop for Locks {
    fn drop(&mut self) {
        // Acquisition follows filename order. Unwind in reverse, including
        // partial acquisition when a later arena cannot be opened.
        while self.0.pop_last().is_some() {}
    }
}
fn acquire(c: &Connection, db: Option<&Path>) -> StoreResult<Locks> {
    let mut locks = Locks::default();
    for (name, _) in arena_names(c)? {
        let path = db.ok_or_else(|| invalid("in-memory model points to a file"))?;
        let dir = SidecarDir::open(path, false)?;
        locks.0.insert(
            name.clone(),
            ExclusiveFile::lock(dir.file(&name, false, false)?)?,
        );
    }
    Ok(locks)
}
fn active_models(c: &Connection, locks: &Locks) -> StoreResult<Vec<ActiveModel>> {
    let mut stmt=c.prepare("SELECT namespace,name,family,version,bits,payload,last_request,slot_index FROM finite_models ORDER BY namespace,name")?;
    let mut rows = stmt.query([])?;
    let mut models = vec![];
    let mut slots = BTreeSet::new();
    while let Some(r) = rows.next()? {
        let namespace: String = r.get(0)?;
        let name: String = r.get(1)?;
        let family: String = r.get(2)?;
        if namespace.is_empty() || name.is_empty() || !super::model::persistent_family(&family) {
            return Err(invalid("invalid model identity in the backup catalogue"));
        }
        let bits = r.get(4)?;
        let (version, payload, state) = if let Some(slot) = r.get::<_, Option<u64>>(7)? {
            let file = arena::filename(&namespace);
            if !slots.insert((file.clone(), slot)) {
                return Err(invalid("duplicate authoritative arena slot"));
            }
            let locked = locks
                .0
                .get(&file)
                .ok_or_else(|| invalid("missing authoritative arena"))?;
            let s = arena::read_locked(locked.file(), slot, bits)?.slot;
            (
                s.generation,
                s.payload,
                Location::Arena {
                    slot,
                    last_request_prefix: hex::encode(s.receipt),
                },
            )
        } else {
            let receipt: Option<String> = r.get(6)?;
            if receipt.as_ref().is_some_and(|s| !lower_hex(s, 64)) {
                return Err(invalid("malformed SQL retry digest"));
            }
            (
                r.get(3)?,
                r.get::<_, Vec<u8>>(5)?,
                Location::Sql {
                    last_request: receipt,
                },
            )
        };
        models.push(ActiveModel {
            namespace,
            name,
            family,
            version,
            payload_bits: bits,
            payload_sha256: sha256_hex(&payload),
            state,
        });
    }
    Ok(models)
}
fn file_hash(file: &mut File) -> StoreResult<(u64, String)> {
    let mut hash = Sha256::new();
    let n = io::copy(file, &mut hash)?;
    Ok((n, hex::encode(hash.finalize())))
}
fn resolve_dest(dest: &Path, excluded: Option<&Path>) -> StoreResult<PathBuf> {
    let dest = std::path::absolute(dest)?;
    if dest.components().any(|part| part == Component::ParentDir) {
        return Err(invalid("destination contains parent traversal"));
    }
    let parent = dest
        .parent()
        .ok_or_else(|| invalid("missing destination parent"))?
        .canonicalize()?;
    let leaf = dest
        .file_name()
        .ok_or_else(|| invalid("invalid destination name"))?;
    let output = parent.join(leaf);
    if excluded.is_some_and(|p| output.starts_with(p))
        || output.ancestors().any(|p| {
            p.file_name()
                .is_some_and(|n| n.to_string_lossy().ends_with(".sidecars"))
        })
    {
        return Err(invalid(
            "destination overlaps an input or sidecar directory",
        ));
    }
    match fs::symlink_metadata(&output) {
        Ok(_) => return Err(io::Error::from(io::ErrorKind::AlreadyExists).into()),
        Err(e) if e.kind() == io::ErrorKind::NotFound => (),
        Err(e) => return Err(e.into()),
    }
    Ok(output)
}
pub(crate) fn sync_dir(path: &Path) -> io::Result<()> {
    #[cfg(unix)]
    {
        File::open(path)?.sync_all()
    }
    #[cfg(windows)]
    {
        use std::os::windows::fs::OpenOptionsExt;
        use windows_sys::Win32::Storage::FileSystem::FILE_FLAG_BACKUP_SEMANTICS;
        File::options()
            .read(true)
            .write(true)
            .custom_flags(FILE_FLAG_BACKUP_SEMANTICS)
            .open(path)?
            .sync_all()
    }
}
pub(crate) fn publish_dir(stage: &Path, dest: &Path) -> io::Result<()> {
    #[cfg(any(target_os = "linux", target_os = "android", target_vendor = "apple"))]
    {
        use rustix::fs::{CWD, RenameFlags, renameat_with};
        renameat_with(CWD, stage, CWD, dest, RenameFlags::NOREPLACE)?;
        Ok(())
    }
    #[cfg(windows)]
    {
        // tempfile's Windows backend uses same-volume MoveFileEx without the
        // replacement flag. The caller supplies the directory barriers.
        tempfile::TempPath::from_path(stage)
            .persist_noclobber(dest)
            .map_err(|e| e.error)
    }
    #[cfg(not(any(
        target_os = "linux",
        target_os = "android",
        target_vendor = "apple",
        windows
    )))]
    {
        Err(io::Error::new(
            io::ErrorKind::Unsupported,
            "no atomic no-replace directory publication",
        ))
    }
}
// Keep the real flush/rename expression as the entire shipping expansion.
macro_rules! barrier {
    ($op:expr, $kind:literal, $object:expr, $io:expr) => {{
        #[cfg(not(feature = "failpoints"))]
        {
            $io
        }
        #[cfg(feature = "failpoints")]
        {
            (|| -> io::Result<()> {
                use crate::platform::failpoints::snapshot;
                let object = $object;
                if snapshot($op, $kind, object, "before")? {
                    $io?;
                    snapshot($op, $kind, object, "after")?;
                }
                Ok(())
            })()
        }
    }};
}

fn finish(
    #[cfg(feature = "failpoints")] op: &str,
    stage: tempfile::TempDir,
    dest: &Path,
    hash: String,
) -> StoreResult<Value> {
    barrier!(op, "staging_root", ".", sync_dir(stage.path()))?;
    barrier!(op, "publish", ".", publish_dir(stage.path(), dest))?;
    // The name is externally visible. A failed barrier can no longer prove rollback.
    barrier!(op, "published_root", ".", sync_dir(dest))
        .and_then(|_| {
            barrier!(
                op,
                "destination_parent",
                "..",
                sync_dir(dest.parent().unwrap())
            )
        })
        .map_err(|e| StoreError::from(e).with_unknown_outcome())?;
    Ok(json!({"directory":dest,"manifest_sha256":hash}))
}
fn staged_image(source: &Connection, root: &Path, locks: &Locks) -> StoreResult<Vec<Entry>> {
    let db = root.join(DB);
    let mut image = Connection::open(&db)?;
    sqlite::online_backup(source, &mut image)?;
    let journal: String =
        image.pragma_update_and_check(None, "journal_mode", "DELETE", |r| r.get(0))?;
    if journal != "delete" {
        return Err(invalid("SQLite image could not be sealed"));
    }
    image.close().map_err(|(_, e)| StoreError::from(e))?;
    let mut file = File::options().read(true).write(true).open(&db)?;
    barrier!("backup", "file", DB, file.sync_all())?;
    let (bytes, sha256) = file_hash(&mut file)?;
    let mut files = vec![Entry {
        path: DB.into(),
        bytes,
        sha256,
    }];
    if !locks.0.is_empty() {
        let dir = SidecarDir::open(&db, true)?;
        for (name, lock) in &locks.0 {
            let mut output = dir.file(name, true, true)?;
            io::copy(&mut lock.file(), &mut output)?;
            barrier!(
                "backup",
                "file",
                &format!("{SIDECARS}/{name}"),
                output.sync_all()
            )?;
            let (bytes, sha256) = file_hash(&mut dir.file(name, false, false)?)?;
            files.push(Entry {
                path: format!("{SIDECARS}/{name}"),
                bytes,
                sha256,
            })
        }
        barrier!("backup", "nested_directory", SIDECARS, dir.sync())?;
    }
    barrier!("backup", "staging_root", ".", sync_dir(root))?;
    Ok(files)
}
fn verify_image(root: &Path, m: &Manifest) -> StoreResult<()> {
    let db = root.join(DB);
    // Inspection must never create recovery journals beside the sealed files.
    let mut header = [0u8; 20];
    File::open(&db)?.read_exact(&mut header)?;
    if &header[..16] != b"SQLite format 3\0" || header[18..20] != [1, 1] {
        return Err(invalid(
            "expected a standalone SQLite rollback-journal image",
        ));
    }
    let c = sqlite::open(&db, OpenMode::ReadOnlyExisting, "default")?;
    let integrity: String = c.query_row("PRAGMA integrity_check", [], |r| r.get(0))?;
    if integrity != "ok" {
        return Err(invalid("SQLite integrity check failed"));
    }
    let (n, hash) = source_export(&c)?;
    if n != m.source_events || hash != m.source_export_sha256 {
        return Err(invalid("logical source export mismatch"));
    }
    let locks = acquire(&c, Some(&db))?;
    let expected = std::iter::once(DB.to_owned())
        .chain(locks.0.keys().map(|k| format!("{SIDECARS}/{k}")))
        .collect::<BTreeSet<_>>();
    if expected != m.files.iter().map(|f| f.path.clone()).collect()
        || expected.len() != m.files.len()
    {
        return Err(invalid("authoritative file set mismatch"));
    }
    if active_models(&c, &locks)? != m.models {
        return Err(invalid("active model projection mismatch"));
    }
    Ok(())
}
fn staging_dir(dest: &Path, prefix: &str) -> io::Result<tempfile::TempDir> {
    let mut builder = tempfile::Builder::new();
    builder.prefix(prefix);
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        builder.permissions(fs::Permissions::from_mode(0o700));
    }
    builder.tempdir_in(dest.parent().unwrap())
}
fn capture(source: &Connection, db: Option<&Path>, dest: &Path) -> StoreResult<Value> {
    let locks = acquire(source, db)?;
    let (source_events, source_export_sha256) = source_export(source)?;
    let models = active_models(source, &locks)?;
    let stage = staging_dir(dest, ".taskmem-backup-")?;
    let files = staged_image(source, stage.path(), &locks)?;
    drop(locks);
    let manifest = Manifest {
        format: "taskmem-backup".into(),
        version: 1,
        files,
        source_events,
        source_export_sha256,
        models,
    };
    verify_image(stage.path(), &manifest)?;
    let raw = serde_json::to_vec(&manifest)?;
    let mut temp = tempfile::NamedTempFile::new_in(stage.path())?;
    temp.write_all(&raw)?;
    barrier!(
        "backup",
        "manifest_file",
        MANIFEST,
        temp.as_file().sync_all()
    )?;
    temp.persist_noclobber(stage.path().join(MANIFEST))
        .map_err(|e| e.error)?;
    finish(
        #[cfg(feature = "failpoints")]
        "backup",
        stage,
        dest,
        sha256_hex(&raw),
    )
}
pub fn backup(db_path: &Path, dest_dir: &Path) -> StoreResult<Value> {
    // Validate without migrations before acquiring a writer or touching the destination.
    let source = sqlite::open(db_path, OpenMode::ReadOnlyExisting, "default")?;
    let db = db_path.canonicalize()?;
    let dest = resolve_dest(dest_dir, Some(&sidecars(&db)))?;
    let mut writer = sqlite::open(&db, OpenMode::ReadWriteExisting, "default")?;
    #[cfg(feature = "failpoints")]
    let _inverted = if crate::platform::failpoints::mutation(
        crate::platform::failpoints::Mutation::InvertLocks,
    ) {
        Some(acquire(&source, Some(&db))?)
    } else {
        None
    };
    let _reservation = sqlite::writer(&mut writer)?;
    capture(&source, Some(&db), &dest)
}
pub fn backup_memory(store: &mut Store, dest_dir: &Path) -> StoreResult<Value> {
    if store.path().is_some() || !store.raw_conn().is_autocommit() {
        return Err(StoreError::invalid(
            "backup_memory requires an idle in-memory store",
        ));
    }
    let dest = resolve_dest(dest_dir, None)?;
    capture(store.raw_conn(), None, &dest)
}

fn valid_entry(e: &Entry) -> bool {
    (e.path == DB
        || e.path
            .strip_prefix("taskmem.sqlite3.sidecars/")
            .and_then(|name| name.strip_suffix(".tmreg"))
            .is_some_and(|h| lower_hex(h, 16)))
        && lower_hex(&e.sha256, 64)
}
fn reject_link(meta: &fs::Metadata) -> StoreResult<()> {
    #[cfg(windows)]
    {
        use std::os::windows::fs::MetadataExt;
        if meta.file_attributes() & 0x400 != 0 {
            return Err(invalid("bundle contains a reparse point"));
        }
    }
    if meta.file_type().is_symlink() {
        return Err(invalid("bundle contains a symlink"));
    }
    Ok(())
}
/// Hold the bundle root and sidecar directory open through the entire copy.
/// Unix opens all children relative to their parent handle. On Windows the
/// directory handle excludes delete sharing while its pathname is in use.
struct InputDir {
    #[cfg_attr(windows, allow(dead_code, reason = "held open to deny delete sharing"))]
    handle: File,
    #[cfg(windows)]
    path: PathBuf,
}
impl InputDir {
    fn open(path: &Path) -> StoreResult<Self> {
        #[cfg(unix)]
        {
            use rustix::fs::{Mode, OFlags, open, openat};
            let mut current = open(
                "/",
                OFlags::RDONLY | OFlags::DIRECTORY | OFlags::CLOEXEC,
                Mode::empty(),
            )
            .map_err(io::Error::from)?;
            for component in std::path::absolute(path)?.components() {
                match component {
                    Component::RootDir => {}
                    Component::Normal(name) => {
                        current = openat(
                            &current,
                            name,
                            OFlags::RDONLY | OFlags::DIRECTORY | OFlags::NOFOLLOW | OFlags::CLOEXEC,
                            Mode::empty(),
                        )
                        .map_err(io::Error::from)?
                    }
                    _ => return Err(invalid("invalid bundle directory path")),
                }
            }
            Ok(Self {
                handle: current.into(),
            })
        }
        #[cfg(windows)]
        {
            use std::os::windows::fs::OpenOptionsExt;
            use windows_sys::Win32::Storage::FileSystem::{
                FILE_FLAG_BACKUP_SEMANTICS, FILE_FLAG_OPEN_REPARSE_POINT, FILE_SHARE_READ,
            };
            let handle = File::options()
                .read(true)
                .share_mode(FILE_SHARE_READ)
                .custom_flags(FILE_FLAG_BACKUP_SEMANTICS | FILE_FLAG_OPEN_REPARSE_POINT)
                .open(path)?;
            let meta = handle.metadata()?;
            reject_link(&meta)?;
            if !meta.is_dir() {
                return Err(invalid("expected bundle directory"));
            }
            Ok(Self {
                handle,
                path: path.to_owned(),
            })
        }
    }
    fn child(&self, name: &str) -> StoreResult<Self> {
        #[cfg(unix)]
        {
            use rustix::fs::{Mode, OFlags, openat};
            let fd = openat(
                &self.handle,
                name,
                OFlags::RDONLY | OFlags::DIRECTORY | OFlags::NOFOLLOW | OFlags::CLOEXEC,
                Mode::empty(),
            )
            .map_err(io::Error::from)?;
            Ok(Self { handle: fd.into() })
        }
        #[cfg(windows)]
        {
            Self::open(&self.path.join(name))
        }
    }
    fn names(&self) -> StoreResult<BTreeSet<String>> {
        let mut names = BTreeSet::new();
        #[cfg(unix)]
        {
            for entry in rustix::fs::Dir::read_from(&self.handle).map_err(io::Error::from)? {
                let entry = entry.map_err(io::Error::from)?;
                let name = entry
                    .file_name()
                    .to_str()
                    .map_err(|_| invalid("invalid bundle filename"))?;
                if name != "." && name != ".." {
                    names.insert(name.to_owned());
                }
            }
        }
        #[cfg(windows)]
        {
            for entry in fs::read_dir(&self.path)? {
                names.insert(
                    entry?
                        .file_name()
                        .into_string()
                        .map_err(|_| invalid("invalid bundle filename"))?,
                );
            }
        }
        Ok(names)
    }
    fn regular(&self, name: &str) -> StoreResult<File> {
        #[cfg(unix)]
        let f = {
            use rustix::fs::{Mode, OFlags, openat};
            File::from(
                openat(
                    &self.handle,
                    name,
                    OFlags::RDONLY | OFlags::NOFOLLOW | OFlags::NONBLOCK | OFlags::CLOEXEC,
                    Mode::empty(),
                )
                .map_err(io::Error::from)?,
            )
        };
        #[cfg(windows)]
        let f = {
            use std::os::windows::fs::OpenOptionsExt;
            use windows_sys::Win32::Storage::FileSystem::{
                FILE_FLAG_OPEN_REPARSE_POINT, FILE_SHARE_READ,
            };
            File::options()
                .read(true)
                .share_mode(FILE_SHARE_READ)
                .custom_flags(FILE_FLAG_OPEN_REPARSE_POINT)
                .open(self.path.join(name))?
        };
        let m = f.metadata()?;
        reject_link(&m)?;
        if !m.is_file() {
            return Err(invalid("expected regular bundle file"));
        }
        Ok(f)
    }
}
pub fn restore(backup_dir: &Path, dest_dir: &Path, manifest_sha256: &str) -> StoreResult<Value> {
    let input = InputDir::open(backup_dir)?;
    let bundle = backup_dir.canonicalize()?;
    let dest = resolve_dest(dest_dir, Some(&bundle))?;
    let mut raw = vec![];
    input.regular(MANIFEST)?.read_to_end(&mut raw)?;
    if sha256_hex(&raw) != manifest_sha256 {
        return Err(invalid("manifest digest mismatch"));
    }
    let m: Manifest = serde_json::from_slice(&raw)?;
    if m.format != "taskmem-backup" || m.version != 1 || !lower_hex(&m.source_export_sha256, 64) {
        return Err(invalid("invalid backup manifest format"));
    }
    let mut expected = BTreeSet::from([MANIFEST.to_owned()]);
    for f in &m.files {
        if !valid_entry(f) || !expected.insert(f.path.clone()) {
            return Err(invalid("invalid or duplicate manifest file"));
        }
    }
    if !expected.contains(DB) {
        return Err(invalid("missing TaskMem image"));
    }
    let has_arena = m.files.len() > 1;
    let mut actual = input.names()?;
    let indir = if has_arena {
        if !actual.remove(SIDECARS) {
            return Err(invalid("missing authoritative arena directory"));
        }
        let dir = input.child(SIDECARS)?;
        actual.extend(
            dir.names()?
                .into_iter()
                .map(|name| format!("{SIDECARS}/{name}")),
        );
        Some(dir)
    } else {
        None
    };
    if actual != expected {
        return Err(invalid("bundle has missing or extra entries"));
    }
    let stage = staging_dir(&dest, ".taskmem-restore-")?;
    if has_arena {
        fs::create_dir(stage.path().join(SIDECARS))?
    }
    for entry in &m.files {
        let mut file = if entry.path == DB {
            input.regular(DB)?
        } else {
            indir
                .as_ref()
                .unwrap()
                .regular(entry.path.rsplit('/').next().unwrap())?
        };
        let path = stage.path().join(&entry.path);
        let mut output = File::create_new(&path)?;
        let bytes = io::copy(&mut file, &mut output)?;
        drop(output);
        if bytes != entry.bytes || file_hash(&mut File::open(path)?)?.1 != entry.sha256 {
            return Err(invalid("backup file size or SHA-256 mismatch"));
        }
    }
    verify_image(stage.path(), &m)?;
    for f in &m.files {
        let file = File::options()
            .write(true)
            .open(stage.path().join(&f.path))?;
        barrier!("restore", "file", &f.path, file.sync_all())?;
    }
    if has_arena {
        barrier!(
            "restore",
            "nested_directory",
            SIDECARS,
            sync_dir(&stage.path().join(SIDECARS))
        )?;
    }
    finish(
        #[cfg(feature = "failpoints")]
        "restore",
        stage,
        &dest,
        manifest_sha256.to_owned(),
    )
}
