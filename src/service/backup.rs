//! Coordinated SQLite and register snapshots. A manifest binds both the raw
//! files and their independently reconstructed logical contents.
use super::Store;
use crate::{
    domain::{StoreError, StoreResult},
    features::digest::{is_lower_hex as lower_hex, sha256_hex},
    platform::locks::ExclusiveFile,
    storage::{
        arena,
        io::{
            filesystem::{SidecarDir, create_private_file, is_symlink_or_reparse},
            sqlite,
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
    #[serde(default)]
    schema_version: Option<i32>,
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
fn inspect_source(path: &Path, write: bool) -> StoreResult<Connection> {
    use rusqlite::OpenFlags as F;
    if !path.metadata()?.is_file() {
        return Err(StoreError::not_found("expected an existing database file"));
    }
    let flags = if write {
        F::SQLITE_OPEN_READ_WRITE
    } else {
        F::SQLITE_OPEN_READ_ONLY
    };
    let conn = Connection::open_with_flags(
        path,
        flags | F::SQLITE_OPEN_NOFOLLOW | F::SQLITE_OPEN_NO_MUTEX,
    )?;
    conn.execute_batch("PRAGMA trusted_schema=OFF; PRAGMA busy_timeout=15000")?;
    crate::storage::schema::inspect(&conn)?;
    Ok(conn)
}
fn schema_version(c: &Connection) -> StoreResult<i32> {
    Ok(c.pragma_query_value(None, "user_version", |r| r.get(0))?)
}
fn has_table(c: &Connection, table: &str) -> StoreResult<bool> {
    Ok(c.query_row(
        "SELECT EXISTS(SELECT 1 FROM sqlite_schema WHERE name=? AND type='table')",
        [table],
        |r| r.get(0),
    )?)
}
fn source_export(c: &Connection) -> StoreResult<(u64, String)> {
    if !has_table(c, "events")? {
        return Ok((0, sha256_hex(&[])));
    }
    let (namespace, join, scope) = if schema_version(c)? >= 5 {
        (
            "n.name",
            "JOIN namespaces n ON n.id=e.namespace_id",
            "namespace_id",
        )
    } else {
        ("e.namespace", "", "namespace")
    };
    let mut stmt=c.prepare(&format!("SELECT {namespace},e.id,e.seq,e.text,e.kind,e.fact_key,e.source,e.tags,e.pinned,e.event_time,e.created_at,e.supersedes,(e.kind!='fact' OR f.event_id IS e.id)
        FROM events e {join} LEFT JOIN facts f ON e.{scope}=f.{scope} AND e.fact_key=f.fact_key ORDER BY {namespace},e.seq"))?;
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
    if !crate::storage::schema::columns(c, "finite_models")?.contains("slot_index") {
        return Ok(names);
    }
    let sql = if schema_version(c)? >= 5 {
        "SELECT DISTINCT n.name FROM finite_models m JOIN namespaces n ON n.id=m.namespace_id WHERE slot_index IS NOT NULL"
    } else {
        "SELECT DISTINCT namespace FROM finite_models WHERE slot_index IS NOT NULL"
    };
    for ns in c.prepare(sql)?.query_map([], |r| r.get::<_, String>(0))? {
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
    let cols = crate::storage::schema::columns(c, "finite_models")?;
    if cols.is_empty() {
        return Ok(vec![]);
    }
    let slot = if cols.contains("slot_index") {
        "slot_index"
    } else {
        "NULL"
    };
    let (ns, join) = if schema_version(c)? >= 5 {
        ("n.name", "JOIN namespaces n ON n.id=m.namespace_id")
    } else {
        ("m.namespace", "")
    };
    let mut stmt=c.prepare(&format!("SELECT {ns},m.name,family,version,bits,payload,last_request,{slot} FROM finite_models m {join} ORDER BY {ns},m.name"))?;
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

/// Typestate for staged snapshot/restore directories: `Staging -> Verified -> Sealed`.
/// Enforces at compile time that an unverified or unsynced tree can never be published.
struct Staging;
struct Verified;
struct Sealed {
    manifest_sha256: String,
}

struct StagedBundle<'a, S> {
    stage: tempfile::TempDir,
    dest: &'a Path,
    manifest: Manifest,
    #[cfg(feature = "failpoints")]
    op: &'static str,
    state: S,
}

impl<'a> StagedBundle<'a, Staging> {
    fn new(
        stage: tempfile::TempDir,
        dest: &'a Path,
        manifest: Manifest,
        #[cfg(feature = "failpoints")] op: &'static str,
    ) -> Self {
        Self {
            stage,
            dest,
            manifest,
            #[cfg(feature = "failpoints")]
            op,
            state: Staging,
        }
    }

    fn verify(self) -> StoreResult<StagedBundle<'a, Verified>> {
        verify_image(self.stage.path(), &self.manifest)?;
        Ok(StagedBundle {
            stage: self.stage,
            dest: self.dest,
            manifest: self.manifest,
            #[cfg(feature = "failpoints")]
            op: self.op,
            state: Verified,
        })
    }
}

impl<'a> StagedBundle<'a, Verified> {
    fn seal_backup(self) -> StoreResult<StagedBundle<'a, Sealed>> {
        let raw = serde_json::to_vec(&self.manifest)?;
        let mut temp = tempfile::NamedTempFile::new_in(self.stage.path())?;
        temp.write_all(&raw)?;
        barrier!(
            "backup",
            "manifest_file",
            MANIFEST,
            temp.as_file().sync_all()
        )?;
        temp.persist_noclobber(self.stage.path().join(MANIFEST))
            .map_err(|e| e.error)?;
        Ok(StagedBundle {
            stage: self.stage,
            dest: self.dest,
            manifest: self.manifest,
            #[cfg(feature = "failpoints")]
            op: self.op,
            state: Sealed {
                manifest_sha256: sha256_hex(&raw),
            },
        })
    }

    fn seal_restore(
        self,
        manifest_sha256: String,
        has_arena: bool,
    ) -> StoreResult<StagedBundle<'a, Sealed>> {
        for f in &self.manifest.files {
            let file = File::options()
                .write(true)
                .open(self.stage.path().join(&f.path))?;
            barrier!("restore", "file", &f.path, file.sync_all())?;
        }
        if has_arena {
            barrier!(
                "restore",
                "nested_directory",
                SIDECARS,
                sync_dir(&self.stage.path().join(SIDECARS))
            )?;
        }
        Ok(StagedBundle {
            stage: self.stage,
            dest: self.dest,
            manifest: self.manifest,
            #[cfg(feature = "failpoints")]
            op: self.op,
            state: Sealed { manifest_sha256 },
        })
    }
}

impl StagedBundle<'_, Sealed> {
    fn publish(self) -> StoreResult<Value> {
        barrier!(self.op, "staging_root", ".", sync_dir(self.stage.path()))?;
        barrier!(
            self.op,
            "publish",
            ".",
            publish_dir(self.stage.path(), self.dest)
        )?;
        // The name is externally visible. A failed barrier can no longer prove rollback.
        barrier!(self.op, "published_root", ".", sync_dir(self.dest))
            .and_then(|_| {
                barrier!(
                    self.op,
                    "destination_parent",
                    "..",
                    sync_dir(self.dest.parent().unwrap())
                )
            })
            .map_err(|e| StoreError::from(e).with_unknown_outcome())?;
        Ok(json!({"directory": self.dest, "manifest_sha256": self.state.manifest_sha256}))
    }
}

fn staged_image(source: &Connection, root: &Path, locks: &Locks) -> StoreResult<Vec<Entry>> {
    let db = root.join(DB);
    drop(create_private_file(&db)?);
    let mut image = Connection::open(&db)?;
    if source.is_autocommit() {
        sqlite::online_backup(source, &mut image)?;
    } else {
        rusqlite::backup::Backup::new(source, &mut image)?.run_to_completion(
            256,
            std::time::Duration::from_millis(1),
            None,
        )?;
    }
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
    let c = inspect_source(&db, false)?;
    if let Some(version) = m.schema_version
        && version != schema_version(&c)?
    {
        return Err(invalid("backup schema version mismatch"));
    }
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
        schema_version: Some(schema_version(source)?),
        files,
        source_events,
        source_export_sha256,
        models,
    };
    StagedBundle::new(
        stage,
        dest,
        manifest,
        #[cfg(feature = "failpoints")]
        "backup",
    )
    .verify()?
    .seal_backup()?
    .publish()
}
pub fn backup(db_path: &Path, dest_dir: &Path) -> StoreResult<Value> {
    // Validate without migrations before acquiring a writer or touching the destination.
    let source = inspect_source(db_path, false)?;
    let db = db_path.canonicalize()?;
    let dest = resolve_dest(dest_dir, Some(&sidecars(&db)))?;
    let view = source.unchecked_transaction()?;
    crate::storage::schema::inspect(&view)?;
    if arena_names(&view)?.is_empty() {
        return capture(&view, Some(&db), &dest);
    }
    drop(view);
    let mut writer = inspect_source(&db, true)?;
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
    if is_symlink_or_reparse(meta) {
        return Err(invalid("bundle contains a symlink or reparse point"));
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
        let mut output = create_private_file(&path)?;
        let bytes = io::copy(&mut file, &mut output)?;
        drop(output);
        if bytes != entry.bytes || file_hash(&mut File::open(path)?)?.1 != entry.sha256 {
            return Err(invalid("backup file size or SHA-256 mismatch"));
        }
    }
    StagedBundle::new(
        stage,
        &dest,
        m,
        #[cfg(feature = "failpoints")]
        "restore",
    )
    .verify()?
    .seal_restore(manifest_sha256.to_owned(), has_arena)?
    .publish()
}

// The format fixes the table and column order at schema 5. Blob and binary64
// cells carry their exact bytes, including the signed-zero bit.
const ARCHIVE_TABLES: &[(&str, &str)] = &[
    ("namespaces", "id"),
    ("events", "id"),
    ("event_vector_overrides", "event_id"),
    ("facts", "namespace_id,fact_key"),
    ("fact_edits", "namespace_id,revision"),
    ("summaries", "namespace_id,lo,hi"),
    ("read_counts", "namespace_id,day,tool"),
    ("recall_feedback_v1", "id"),
    ("namespace_state", "namespace_id"),
    ("finite_models", "namespace_id,name"),
    ("lcode_threads", "namespace_id,thread"),
    ("lcode_retrieval", "namespace_id,thread"),
    ("lcode_checks", "namespace_id,thread,item"),
    ("lcode_replies", "namespace_id,thread"),
    ("profile_turns", "id"),
    ("sqlite_sequence", "name"),
];

#[derive(Serialize, Deserialize)]
#[serde(untagged)]
enum Cell {
    Null,
    Integer(i64),
    Text(String),
    Blob { blob: String },
    Real { binary64: String },
}
impl Cell {
    fn read(row: &rusqlite::Row, i: usize) -> StoreResult<Self> {
        use rusqlite::types::ValueRef::*;
        Ok(match row.get_ref(i)? {
            Null => Self::Null,
            Integer(x) => Self::Integer(x),
            Real(x) => Self::Real {
                binary64: format!("{:016x}", x.to_bits()),
            },
            Text(_) => Self::Text(row.get(i)?),
            Blob(b) => Self::Blob {
                blob: hex::encode(b),
            },
        })
    }
    fn into_sql(self) -> StoreResult<rusqlite::types::Value> {
        use rusqlite::types::Value;
        Ok(match self {
            Self::Null => Value::Null,
            Self::Integer(x) => Value::Integer(x),
            Self::Text(x) => Value::Text(x),
            Self::Blob { blob } => {
                Value::Blob(hex::decode(blob).map_err(|_| invalid("invalid archive blob"))?)
            }
            Self::Real { binary64 } => Value::Real(f64::from_bits(
                u64::from_str_radix(&binary64, 16)
                    .map_err(|_| invalid("invalid archive binary64"))?,
            )),
        })
    }
}
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct LogicalArchive {
    format: String,
    schema_version: i32,
    tables: BTreeMap<String, Vec<Vec<Cell>>>,
    arenas: BTreeMap<String, String>,
}

impl Store {
    /// Write a logical archive from one pinned SQLite view and locked authoritative arenas.
    pub fn export_archive(&self, path: &Path) -> StoreResult<Value> {
        use crate::features::digest::{canonical_json, json_digest};
        let mut tx = self.raw_conn().unchecked_transaction()?;
        // A promoted register may advance without changing its SQLite payload. Hold
        // the same writer-before-arena reservation as a coordinated physical backup.
        let mut writer;
        let reservation = if arena_names(&tx)?.is_empty() {
            None
        } else {
            drop(tx);
            writer = inspect_source(
                self.path()
                    .ok_or_else(|| invalid("missing arena database"))?,
                true,
            )?;
            let reservation = sqlite::writer(&mut writer)?;
            tx = self.raw_conn().unchecked_transaction()?;
            Some(reservation)
        };
        let locks = acquire(&tx, self.path())?;
        active_models(&tx, &locks)?;
        let mut tables = BTreeMap::new();
        for &(table, primary_key) in ARCHIVE_TABLES {
            let mut stmt = tx.prepare(&format!("SELECT * FROM {table} ORDER BY {primary_key}"))?;
            let width = stmt.column_count();
            let mut cursor = stmt.query([])?;
            let mut data = Vec::new();
            while let Some(row) = cursor.next()? {
                data.push(
                    (0..width)
                        .map(|i| Cell::read(row, i))
                        .collect::<StoreResult<_>>()?,
                );
            }
            tables.insert(table.to_owned(), data);
        }
        let mut arenas = BTreeMap::new();
        for (name, locked) in &locks.0 {
            let mut bytes = Vec::new();
            locked.file().read_to_end(&mut bytes)?;
            arenas.insert(name.clone(), hex::encode(bytes));
        }
        drop(locks);
        tx.commit()?;
        drop(reservation);
        let payload = serde_json::to_value(LogicalArchive {
            format: "taskmem-logical-v1".into(),
            schema_version: 5,
            tables,
            arenas,
        })?;
        let checksum = json_digest(&payload)?;
        let json = canonical_json(&json!({"sha256":checksum,"archive":payload}))?;
        let parent = path
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or(Path::new("."));
        let mut staged = tempfile::NamedTempFile::new_in(parent)?;
        let mut gzip =
            flate2::write::GzEncoder::new(staged.as_file_mut(), flate2::Compression::best());
        gzip.write_all(json.as_bytes())?;
        gzip.finish()?.sync_all()?;
        staged.persist_noclobber(path).map_err(|e| e.error)?;
        sync_dir(parent)?;
        Ok(json!({"sha256":checksum,"schema_version":5}))
    }

    /// Restore into an empty store. Preserve event IDs, allocator high-water marks,
    /// keyed edit history, overrides and authoritative model retry receipts.
    pub fn import_archive(&self, path: &Path) -> StoreResult<Value> {
        self.writable()?;
        let mut envelope: Value =
            serde_json::from_reader(flate2::read::MultiGzDecoder::new(File::open(path)?))?;
        let checksum = envelope["sha256"]
            .as_str()
            .ok_or_else(|| invalid("archive checksum missing"))?
            .to_owned();
        let payload = envelope["archive"].take();
        if crate::features::digest::json_digest(&payload)? != checksum {
            return Err(invalid("archive checksum mismatch"));
        }
        let mut archive: LogicalArchive = serde_json::from_value(payload)?;
        if archive.format != "taskmem-logical-v1"
            || archive.schema_version != 5
            || archive.tables.len() != ARCHIVE_TABLES.len()
        {
            return Err(invalid("unsupported logical archive"));
        }
        let tx = rusqlite::Transaction::new_unchecked(
            self.raw_conn(),
            rusqlite::TransactionBehavior::Immediate,
        )?;
        tx.execute_batch("PRAGMA defer_foreign_keys=ON")?;
        for &(table, _) in ARCHIVE_TABLES {
            let data = archive
                .tables
                .remove(table)
                .ok_or_else(|| invalid("missing archive table"))?;
            if table == "sqlite_sequence" {
                tx.execute("DELETE FROM sqlite_sequence", [])?;
            } else if tx.query_row(&format!("SELECT EXISTS(SELECT 1 FROM {table})"), [], |r| {
                r.get::<_, bool>(0)
            })? {
                return Err(StoreError::conflict(
                    "logical import requires an empty destination",
                ));
            }
            let cols = crate::storage::schema::columns(&tx, table)?.len();
            let placeholders = vec!["?"; cols].join(",");
            let mut insert = tx.prepare(&format!("INSERT INTO {table} VALUES({placeholders})"))?;
            for row in data {
                if row.len() != cols {
                    return Err(invalid("wrong archive column count"));
                }
                let cells = row
                    .into_iter()
                    .map(Cell::into_sql)
                    .collect::<StoreResult<Vec<_>>>()?;
                insert.execute(rusqlite::params_from_iter(cells))?;
            }
        }
        if tx.query_row(
            "SELECT EXISTS(SELECT 1 FROM pragma_foreign_key_check)",
            [],
            |r| r.get::<_, bool>(0),
        )? {
            return Err(invalid("archive foreign key mismatch"));
        }
        tx.execute(
            "INSERT INTO event_fts(rowid,text) SELECT id,text FROM events WHERE kind!='redacted'",
            [],
        )?;
        let names = arena_names(&tx)?;
        if names.keys().ne(archive.arenas.keys()) {
            return Err(invalid("archive authoritative arena set mismatch"));
        }
        if !names.is_empty() {
            let db = self.path().ok_or_else(|| {
                invalid("archive with register arenas requires a file-backed store")
            })?;
            let dir = SidecarDir::open(db, true)?;
            let mut stages = Vec::new();
            for (name, ns) in names {
                let bytes = hex::decode(archive.arenas.remove(&name).unwrap())
                    .map_err(|_| invalid("invalid archive arena"))?;
                let mut slots=tx.prepare("SELECT slot_index,bits FROM finite_models WHERE namespace_id=(SELECT id FROM namespaces WHERE name=?) AND slot_index IS NOT NULL")?;
                for row in
                    slots.query_map([ns], |r| Ok((r.get::<_, usize>(0)?, r.get::<_, u32>(1)?)))?
                {
                    let (slot, bits) = row?;
                    let off = slot
                        .checked_mul(arena::RECORD_SIZE)
                        .ok_or_else(|| invalid("archive arena offset overflow"))?;
                    arena::select(
                        bits,
                        bytes
                            .get(off..)
                            .map(|b| &b[..b.len().min(arena::RECORD_SIZE)])
                            .ok_or_else(|| invalid("missing archive arena slot"))?,
                    )?;
                }
                match dir.file(&name, false, false) {
                    Ok(mut f) => {
                        let mut existing = Vec::new();
                        f.read_to_end(&mut existing)?;
                        if existing != bytes {
                            return Err(StoreError::conflict(
                                "destination already has a different register arena",
                            ));
                        }
                    }
                    Err(e) if e.kind() == io::ErrorKind::NotFound => {
                        stages.push(dir.stage(&name, &bytes)?)
                    }
                    Err(e) => return Err(e.into()),
                }
            }
            for stage in stages {
                stage.publish()?;
            }
        }
        tx.commit()?;
        self.recall_cache.clear();
        Ok(json!({"sha256":checksum,"schema_version":5}))
    }
}
