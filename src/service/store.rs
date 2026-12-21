use crate::{
    domain::{
        EventKind, EventRecord, Namespace, RegisterPromotionMode, StoreError, StoreResult,
        evidence::{COORDINATION_SCHEMA_VERSION, SCHEMA_VERSION, validate_text},
    },
    storage::{
        events::{self, Note, ReadCount},
        io::{
            filesystem::SidecarDir,
            sqlite::{self, OpenMode},
        },
        schema,
    },
};
use rusqlite::{Connection, OptionalExtension, TransactionBehavior, params};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, HashSet},
    fs,
    io::Write,
    path::{Path, PathBuf},
    time::{SystemTime, UNIX_EPOCH},
};

#[derive(Debug, Clone)]
pub struct StoreConfig {
    pub path: PathBuf,
    pub namespace: String,
    pub profile_owner: Option<String>,
    pub mode: OpenMode,
    pub register_promotion: RegisterPromotionMode,
}
impl StoreConfig {
    pub fn new(path: impl Into<PathBuf>, namespace: impl Into<String>) -> Self {
        Self {
            path: path.into(),
            namespace: namespace.into(),
            profile_owner: None,
            mode: OpenMode::ReadWriteCreate,
            register_promotion: RegisterPromotionMode::Auto,
        }
    }
    pub(crate) fn filesystem_path(&self) -> StoreResult<Option<PathBuf>> {
        if self.mode == OpenMode::InMemory
            || (self.path == Path::new(":memory:") && self.mode == OpenMode::ReadWriteCreate)
        {
            return Ok(None);
        }
        if self.path == Path::new(":memory:") {
            return Err(StoreError::invalid(
                "file open mode requires a database path",
            ));
        }
        let path = match self.path.strip_prefix("~") {
            Ok(relative) => std::env::home_dir()
                .ok_or_else(|| StoreError::invalid("could not resolve home directory"))?
                .join(relative),
            Err(_) => self.path.clone(),
        };
        Ok(Some(std::path::absolute(path)?))
    }
}
pub struct Store {
    pub(crate) conn: Connection,
    pub(crate) namespace: String,
    pub(crate) path: Option<PathBuf>,
    pub(crate) promotion: RegisterPromotionMode,
    mode: OpenMode,
    profile_owner: String,
    pub(crate) recall_cache: std::sync::Arc<super::recall::RecallCache>,
    pub(crate) clock: fn() -> f64,
}
pub(crate) fn now() -> f64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_or_else(|e| -e.duration().as_secs_f64(), |t| t.as_secs_f64())
}
pub(crate) fn event_json(conn: &Connection, event: &EventRecord) -> StoreResult<Value> {
    let active = event.kind != "fact"
        || conn.query_row(
            "SELECT EXISTS(SELECT 1 FROM facts WHERE namespace_id=(SELECT id FROM namespaces WHERE name=?) AND fact_key=? AND event_id=?)",
            params![event.namespace, event.fact_key, event.id],
            |r| r.get::<_, bool>(0),
        )?;
    Ok(project_event(event, active))
}
pub(crate) fn project_event(event: &EventRecord, active: bool) -> Value {
    json!({
        "id":event.id,
        "seq": event.seq,
        "text": event.text,
        "kind": event.kind,
        "key": event.fact_key,
        "source": event.source,
        "tags": event.tags,
        "pin": event.pinned,
        "event_time": event.event_time,
        "created_at": event.created_at,
        "supersedes": event.supersedes,
        "active": active
    })
}
impl Store {
    pub fn open(config: StoreConfig) -> StoreResult<Self> {
        Self::open_with_clock(config, now)
    }
    pub fn open_with_clock(config: StoreConfig, clock: fn() -> f64) -> StoreResult<Self> {
        let path = config.filesystem_path()?;
        let mode = if path.is_none() {
            OpenMode::InMemory
        } else {
            config.mode
        };
        let owner = config
            .profile_owner
            .unwrap_or_else(|| config.namespace.clone());
        Namespace::parse(&owner)?;
        let conn = sqlite::open(
            path.as_deref().unwrap_or(Path::new(":memory:")),
            mode,
            &config.namespace,
        )?;
        let recall_cache = super::recall::RecallCache::for_database(path.as_deref())?;
        Ok(Self {
            conn,
            namespace: config.namespace,
            path,
            profile_owner: owner,
            recall_cache,
            clock,
            mode,
            promotion: config.register_promotion,
        })
    }
    pub fn open_existing(path: impl Into<PathBuf>, ns: &str) -> StoreResult<Self> {
        Self::open(StoreConfig {
            mode: OpenMode::ReadWriteExisting,
            ..StoreConfig::new(path, ns)
        })
    }
    pub fn open_read_only(path: impl Into<PathBuf>, ns: &str) -> StoreResult<Self> {
        Self::open(StoreConfig {
            mode: OpenMode::ReadOnlyExisting,
            ..StoreConfig::new(path, ns)
        })
    }
    pub fn open_memory(ns: &str) -> StoreResult<Self> {
        Self::open(StoreConfig::new(":memory:", ns))
    }
    pub fn namespace(&self) -> &str {
        &self.namespace
    }
    pub fn profile_owner(&self) -> &str {
        &self.profile_owner
    }
    pub fn path(&self) -> Option<&Path> {
        self.path.as_deref()
    }
    pub fn close(self) -> StoreResult<()> {
        self.conn.close().map_err(|(_, error)| error.into())
    }
    pub fn raw_conn(&self) -> &Connection {
        &self.conn
    }
    pub fn raw_conn_mut(&mut self) -> &mut Connection {
        &mut self.conn
    }
    pub(crate) fn writable(&self) -> StoreResult<()> {
        if self.mode == OpenMode::ReadOnlyExisting {
            return Err(StoreError::database(
                "OperationalError",
                "attempt to write a readonly database",
            ));
        }
        Ok(())
    }
    pub fn note(&mut self, note: &Note) -> StoreResult<Value> {
        self.note_if(note, None)
    }
    pub fn fact(
        &mut self,
        key: &str,
        text: &str,
        idempotency_key: Option<&str>,
    ) -> StoreResult<Value> {
        self.note(&Note {
            text: text.into(),
            key: Some(key.into()),
            kind: EventKind::Fact,
            idempotency_key: idempotency_key.map(str::to_owned),
            source: None,
            tags: vec![],
            pin: false,
            event_time: None,
        })
    }
    pub fn revise(&mut self, seq: i64, text: &str) -> StoreResult<Value> {
        self.edit(seq, Some(text))
    }
    pub fn redact(&mut self, seq: i64) -> StoreResult<Value> {
        self.edit(seq, None)
    }
    fn edit(&mut self, seq: i64, text: Option<&str>) -> StoreResult<Value> {
        self.writable()?;
        if seq < 0 || seq > events::namespace_state(&self.conn, &self.namespace)?.revision {
            return Err(StoreError::invalid(
                "Unknown source sequence in this namespace",
            ));
        }
        let e = events::edit(&mut self.conn, &self.namespace, seq, text)?;
        let mut result = json!({
            "id":e.event.id,
            "seq": seq,
            "changed": e.changed,
            "summaries_invalidated": e.summaries_invalidated,
            "index_invalidated": e.index_invalidated,
            "merge_due": e.summaries_invalidated>0
        });
        if text.is_some() {
            result["event"] = event_json(&self.conn, &e.event)?
        } else {
            result["redacted"] = true.into();
            if e.changed {
                // A tombstone cannot acquire a later successor. Its fact edit and the
                // retained supersedes links identify whether this edit removed a pointer.
                let was_current: bool = self.conn.query_row(
                    "SELECT EXISTS(SELECT 1 FROM fact_edits WHERE namespace_id=(SELECT id FROM namespaces WHERE name=?1) AND source_seq=?2)
                     AND NOT EXISTS(SELECT 1 FROM events WHERE namespace_id=(SELECT id FROM namespaces WHERE name=?1) AND supersedes=?3)",
                    params![self.namespace, seq, e.event.id],
                    |r| r.get(0),
                )?;
                result["was_current_fact"] = was_current.into()
            }
        }
        if e.changed {
            self.recall_cache.clear();
            result["storage_scrub"] = self.scrub()?["storage_scrub"].take();
        }
        Ok(result)
    }
    pub fn export(&mut self) -> StoreResult<Vec<Value>> {
        let tx = self.conn.transaction()?;
        events::events(&tx, &self.namespace)?
            .iter()
            .map(|e| event_json(&tx, e))
            .collect()
    }
    pub fn scrub(&mut self) -> StoreResult<Value> {
        self.writable()?;
        let Some(path) = self.path.as_deref() else {
            return Ok(json!({"storage_scrub":{"complete":true,"detail":"in-memory database"}}));
        };
        let result = (|| -> StoreResult<()> {
            self.conn.pragma_update(None, "secure_delete", true)?;
            // Serialize orphan selection and deletion with publication of a new index.
            let tx = self
                .conn
                .transaction_with_behavior(TransactionBehavior::Immediate)?;
            let mut live = tx.prepare(
                "SELECT sidecar_relpath FROM snapshots WHERE sidecar_relpath IS NOT NULL",
            )?;
            let names = live
                .query_map([], |r| r.get::<_, String>(0))?
                .collect::<Result<HashSet<_>, _>>()?;
            drop(live);
            scrub_orphans(path, &names, None)?;
            tx.commit()?;
            let checkpoint = |c: &Connection| -> StoreResult<()> {
                if c.query_row("PRAGMA wal_checkpoint(TRUNCATE)", [], |r| {
                    r.get::<_, i64>(0)
                })? != 0
                {
                    return Err(StoreError::busy(
                        "Another connection kept the write-ahead log open; close it and run scrub",
                    ));
                }
                Ok(())
            };
            checkpoint(&self.conn)?;
            self.conn.execute_batch("VACUUM")?;
            checkpoint(&self.conn)
        })();
        Ok(json!({
            "storage_scrub":{"complete":result.is_ok(),
            "detail": result.err().map_or_else(||"Database rewritten, write-ahead log truncated, and orphaned sidecars scrubbed".into(),|e|e.message)}
        }))
    }
    pub fn gc_sidecars(&self, ns: &str) -> StoreResult<Value> {
        self.writable()?;
        Namespace::parse(ns)?;
        collect_sidecars(&self.conn, self.path(), ns)?;
        Ok(json!({"namespace":ns,"complete":true}))
    }
    pub fn purge_namespace(&self, ns: &str) -> StoreResult<Value> {
        self.writable()?;
        Namespace::parse(ns)?;
        let tx = rusqlite::Transaction::new_unchecked(&self.conn, TransactionBehavior::Immediate)?;
        let arena = crate::storage::arena::filename(ns);
        let authority:bool=tx.query_row("SELECT EXISTS(SELECT 1 FROM finite_models WHERE namespace_id=(SELECT id FROM namespaces WHERE name=?) AND slot_index IS NOT NULL)",[ns],|r|r.get(0))?;
        let arena_exists = if let Some(path) = self.path() {
            match SidecarDir::open(path, false).and_then(|d| d.file(&arena, false, false)) {
                Ok(_) => true,
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => false,
                Err(e) => return Err(e.into()),
            }
        } else {
            false
        };
        if authority || arena_exists {
            return Err(StoreError::conflict(
                "namespace has an authoritative register arena",
            ));
        }
        tx.execute("INSERT INTO event_fts(event_fts,rowid,text) SELECT 'delete',id,text FROM events WHERE namespace_id=(SELECT id FROM namespaces WHERE name=?) AND kind!='redacted'",[ns])?;
        for table in schema::SCOPED_TABLES.iter().rev() {
            tx.execute(&format!("DELETE FROM {table} WHERE namespace_id=(SELECT id FROM namespaces WHERE name=?)"),[ns])?;
        }
        // Profile owners can span evidence namespaces. Only the materializer
        // journal uses its conversation field as an evidence namespace.
        tx.execute(
            "DELETE FROM profile_turns WHERE owner=? AND conversation=?",
            params!["\0taskmem/materializer/v1", ns],
        )?;
        crate::storage::coordination::purge(&tx, ns)?;
        let removed = tx.execute("DELETE FROM namespaces WHERE name=?", [ns])?;
        tx.commit()?;
        self.recall_cache.clear();
        let gc = collect_sidecars(&self.conn, self.path(), ns);
        Ok(
            json!({"namespace":ns,"removed":removed!=0,"sidecar_gc_complete":gc.is_ok(),"sidecar_gc_error":gc.err().map(|e|e.message)}),
        )
    }
    pub fn compact_vectors(&mut self, vacuum: bool) -> StoreResult<Value> {
        self.writable()?;
        let free: u64 = self
            .conn
            .pragma_query_value(None, "freelist_count", |r| r.get(0))?;
        let vacuumed = vacuum && free != 0;
        let mut result = json!({"converted":0,"vacuumed":vacuumed});
        if vacuumed {
            result["storage_scrub"] = self.scrub()?["storage_scrub"].take();
        }
        Ok(result)
    }
    pub fn record_read(
        &mut self,
        tool: &str,
        returned: u32,
        repository: Option<&str>,
    ) -> StoreResult<()> {
        self.writable()?;
        validate_text(tool, "tool", 100)?;
        if let Some(repo) = repository {
            validate_text(repo, "repository", 512)?
        }
        if returned > 1 << 31 {
            return Err(StoreError::invalid("returned exceeds limit"));
        }
        events::record_read(
            &self.conn,
            &self.namespace,
            tool,
            repository,
            returned,
            (self.clock)(),
        )
    }
    pub fn usage(&self) -> StoreResult<Value> {
        super::read_counts::synchronize(self.path(), None, || false)?;
        let tx = self.conn.unchecked_transaction()?;
        let mut stmt=tx.prepare("SELECT name FROM namespaces WHERE id IN (SELECT namespace_id FROM events WHERE kind!='redacted' UNION SELECT namespace_id FROM read_counts UNION SELECT namespace_id FROM finite_models)")?;
        let mut scopes = vec![];
        for ns in stmt.query_map([], |r| r.get::<_, String>(0))? {
            let ns = ns?;
            let (count, auto, last): (u64, u64, Option<f64>) = tx.query_row(
                "SELECT count(*),coalesce(sum(EXISTS(SELECT 1 FROM json_each(tags) WHERE value='auto')),0),max(created_at)
                FROM events
                WHERE namespace_id=(SELECT id FROM namespaces WHERE name=?) AND kind!='redacted'",
                [&ns],
                |r| Ok((r.get(0)?, r.get(1)?, r.get(2)?)),
            )?;
            let reads = events::read_counts(&tx, &ns)?;
            let repo = reads
                .iter()
                .filter(|r| r.repository.is_some())
                .max_by(|a, b| a.last_at.total_cmp(&b.last_at))
                .and_then(|r| r.repository.as_ref());
            let totals = read_totals(&reads);
            let at = last
                .unwrap_or_default()
                .max(totals["last_read_at"].as_f64().unwrap_or_default());
            scopes.push((
                at,
                json!({
                    "namespace":ns,
                    "repository": repo,
                    "sources": count,
                    "auto_sources": auto,
                    "last_write_at": last,
                    "reads": totals
                }),
            ))
        }
        scopes.sort_by(|a, b| {
            b.0.total_cmp(&a.0)
                .then_with(|| a.1["namespace"].as_str().cmp(&b.1["namespace"].as_str()))
        });
        Ok(json!({
            "namespaces":scopes.into_iter().map(|(_,v)|v).collect::<Vec<_>>(),
            "counted": "MCP wake and recall calls since read counting was installed; CLI reads are not counted."
        }))
    }
    pub fn stats(&self) -> StoreResult<Value> {
        super::read_counts::synchronize(self.path(), None, || false)?;
        self.committed_stats()
    }
    pub(crate) fn committed_stats(&self) -> StoreResult<Value> {
        let c = self.conn.unchecked_transaction()?;
        let ns = &self.namespace;
        let state = events::namespace_state(&c, ns)?;
        let encoder = schema::namespace_encoder(&c, ns)?;
        let counts = c
            .prepare("SELECT kind,count(*) FROM events WHERE namespace_id=(SELECT id FROM namespaces WHERE name=?) GROUP BY kind")?
            .query_map([ns], |r| Ok((r.get::<_, String>(0)?, r.get::<_, u64>(1)?)))?
            .collect::<Result<BTreeMap<_, _>, _>>()?;
        let (last, auto): (Option<f64>, u64) = c.query_row(
            "SELECT max(created_at),coalesce(sum(EXISTS(SELECT 1 FROM json_each(tags) WHERE value='auto')),0)
            FROM events
            WHERE namespace_id=(SELECT id FROM namespaces WHERE name=?)",
            [ns],
            |r| Ok((r.get(0)?, r.get(1)?)),
        )?;
        let count = |sql: &str| c.query_row(sql, [ns], |r| r.get::<_, u64>(0));
        let reads = events::read_counts(&c, ns)?;
        let mut groups: BTreeMap<String, Vec<ReadCount>> = BTreeMap::new();
        let mut totals = read_totals(&reads);
        for r in reads {
            groups.entry(r.tool.clone()).or_default().push(r)
        }
        totals["by_tool"] = json!(
            groups
                .into_iter()
                .map(|(k, v)| (k, read_totals(&v)))
                .collect::<BTreeMap<_, _>>()
        );
        let eligible_count: i64 = c.query_row(
            "SELECT count(*) FROM events e
             LEFT JOIN facts f ON f.namespace_id=e.namespace_id AND f.fact_key=e.fact_key
             WHERE e.namespace_id=(SELECT id FROM namespaces WHERE name=?)
               AND e.kind!='redacted' AND (e.kind!='fact' OR f.event_id=e.id)",
            [ns],
            |r| r.get(0),
        )?;
        let snap=c.query_row("SELECT format_version,state_version,state_digest,feature_version,sidecar_relpath,coalesce(nullif(file_bytes,0),length(data),0)
            FROM snapshots
            WHERE namespace_id=(SELECT id FROM namespaces WHERE name=?)",[ns],|r|Ok((r.get::<_,i64>(0)?,r.get::<_,i64>(1)?,r.get::<_,String>(2)?,r.get::<_,String>(3)?,r.get::<_,Option<String>>(4)?,r.get::<_,u64>(5)?))).optional()?;
        let (mut status, mut bytes, mut sidecar, mut legacy) = ("absent", 0, 0, 0);
        if let Some((format, version, digest, feature, name, n)) = snap {
            status = if format == 2
                && version == state.state_version
                && digest == state.state_digest
                && feature == encoder
                && state.active_count == eligible_count
            {
                "fresh"
            } else {
                "stale"
            };
            bytes = n;
            if format < 1 {
                legacy = n
            }
            if let (Some(p), Some(name)) = (&self.path, name) {
                sidecar = SidecarDir::open(p, false)
                    .and_then(|d| d.file(&name, false, false))
                    .and_then(|f| f.metadata())
                    .map_or(0, |m| m.len())
            }
        }
        let size = self.path.as_ref().map_or(0, |p| {
            ["", "-shm", "-wal"]
                .iter()
                .map(|suffix| {
                    let mut name = p.as_os_str().to_owned();
                    name.push(suffix);
                    fs::metadata(name).map_or(0, |m| m.len())
                })
                .sum::<u64>()
        });
        Ok(json!({
                "namespace":ns,
                "schema_version": if schema::has_coordination(&self.conn)? {
                    COORDINATION_SCHEMA_VERSION
                } else {
                    SCHEMA_VERSION
                },
                "source_count": counts.values().sum::<u64>(),
                "counts_by_kind": counts,
                "active_facts": count("SELECT count(*)
                FROM facts
                WHERE namespace_id=(SELECT id FROM namespaces WHERE name=?)")?,
                "summaries": count("SELECT count(*)
                FROM summaries
                WHERE namespace_id=(SELECT id FROM namespaces WHERE name=?)")?,
                "auto_sources": auto,
                "source_revision": state.revision,
                "state_version": state.state_version,
                "last_write_at": last,
                "reads": totals,
                "feature_space": encoder,"fts5":true,
                "index_status": status,
                "index_bytes": bytes,
                "sidecar_bytes": sidecar,
                "index_json_chars": legacy,
                "database_and_wal_bytes": size,
        "limits":[
            "Source archive grows with notes; context is bounded in characters, not tokens.",
            "Lexical hashing has no pretrained semantic understanding.",
            "Summary fidelity is unverified; exact sources and prior fact versions remain accessible unless revised or redacted.",
            "Revise and redact rewrite this database only; backups, snapshots, and synchronized copies keep earlier text.",
            "Hybrid ranking scans source features in this prototype; only metric mode uses prototype pruning.",
            "Namespaces organize a shared database; they are not access-control boundaries."
        ]}))
    }
}
fn read_totals(rows: &[ReadCount]) -> Value {
    let total: i64 = rows.iter().map(|r| r.reads).sum();
    let hits: i64 = rows.iter().map(|r| r.hits).sum();
    json!({
        "total":total,
        "with_results": hits,
        "empty": total-hits,
        "last_read_at": rows.iter().map(|r|r.last_at).max_by(f64::total_cmp)
    })
}

pub(crate) fn collect_sidecars(c: &Connection, path: Option<&Path>, ns: &str) -> StoreResult<()> {
    let Some(path) = path else { return Ok(()) };
    let tx = rusqlite::Transaction::new_unchecked(c, TransactionBehavior::Immediate)?;
    let names = tx
        .prepare("SELECT sidecar_relpath FROM snapshots WHERE sidecar_relpath IS NOT NULL")?
        .query_map([], |r| r.get::<_, String>(0))?
        .collect::<rusqlite::Result<HashSet<_>>>()?;
    let prefix = format!(
        "{}.v",
        &crate::features::digest::sha256_hex(ns.as_bytes())[..16]
    );
    scrub_orphans(path, &names, Some(&prefix))?;
    tx.commit()?;
    Ok(())
}

fn dead_index(name: &str, live: &HashSet<String>, prefix: Option<&str>) -> bool {
    if let Some(prefix) = prefix {
        return !live.contains(name)
            && name
                .strip_prefix(prefix)
                .and_then(|n| n.strip_suffix(".tmidx"))
                .and_then(|n| n.split_once('.'))
                .is_some_and(|(version, digest)| {
                    version.parse::<u64>().is_ok()
                        && crate::features::digest::is_lower_hex(digest, 64)
                });
    }
    !live.contains(name) && (name.ends_with(".tmidx") || name.ends_with(".tmp"))
}
fn erase_file(file: &mut fs::File) -> StoreResult<()> {
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        if file.metadata()?.nlink() != 1 {
            return Err(StoreError::record("orphan sidecar has multiple hard links"));
        }
    }
    let mut len = file.metadata()?.len();
    let zero = [0u8; 32768];
    while len > 0 {
        let n = len.min(zero.len() as u64) as usize;
        file.write_all(&zero[..n])?;
        len -= n as u64
    }
    file.sync_all()?;
    Ok(())
}
#[cfg(unix)]
fn scrub_orphans(path: &Path, live: &HashSet<String>, prefix: Option<&str>) -> StoreResult<()> {
    use rustix::fs::{AtFlags, Dir, Mode, OFlags, open, openat, unlinkat};
    let flags = OFlags::RDONLY | OFlags::DIRECTORY | OFlags::NOFOLLOW | OFlags::CLOEXEC;
    let base = open(
        path.parent()
            .ok_or_else(|| StoreError::invalid("missing database parent"))?,
        flags,
        Mode::empty(),
    )
    .map_err(std::io::Error::from)?;
    let mut name = path
        .file_name()
        .ok_or_else(|| StoreError::invalid("missing database filename"))?
        .to_os_string();
    name.push(".sidecars");
    let dir = match openat(&base, name, flags, Mode::empty()) {
        Ok(fd) => fd,
        Err(rustix::io::Errno::NOENT) => return Ok(()),
        Err(e) => return Err(std::io::Error::from(e).into()),
    };
    for entry in Dir::read_from(&dir).map_err(std::io::Error::from)? {
        let entry = entry.map_err(std::io::Error::from)?;
        let leaf = entry.file_name();
        if !leaf.to_str().is_ok_and(|s| dead_index(s, live, prefix)) {
            continue;
        }
        let metadata = rustix::fs::statat(&dir, leaf, AtFlags::SYMLINK_NOFOLLOW)
            .map_err(std::io::Error::from)?;
        if rustix::fs::FileType::from_raw_mode(metadata.st_mode)
            != rustix::fs::FileType::RegularFile
        {
            continue;
        }
        // Namespace GC unlinks stale names. Only an explicit scrub overwrites bytes.
        if prefix.is_none() {
            let fd = openat(
                &dir,
                leaf,
                OFlags::RDWR | OFlags::NOFOLLOW | OFlags::NONBLOCK | OFlags::CLOEXEC,
                Mode::empty(),
            )
            .map_err(std::io::Error::from)?;
            let mut file = fs::File::from(fd);
            if !file.metadata()?.is_file() {
                return Err(StoreError::record("unexpected orphan file type"));
            }
            erase_file(&mut file)?;
        }
        unlinkat(&dir, leaf, AtFlags::empty()).map_err(std::io::Error::from)?;
    }
    rustix::fs::fsync(dir).map_err(std::io::Error::from)?;
    Ok(())
}
#[cfg(windows)]
fn scrub_orphans(path: &Path, live: &HashSet<String>, prefix: Option<&str>) -> StoreResult<()> {
    let dir = match SidecarDir::open(path, false) {
        Ok(d) => d,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(()),
        Err(e) => return Err(e.into()),
    };
    let mut sidepath = path.as_os_str().to_owned();
    sidepath.push(".sidecars");
    for entry in fs::read_dir(sidepath)? {
        let entry = entry?;
        let name = entry.file_name();
        let Some(name) = name.to_str() else { continue };
        if !entry.file_type()?.is_file() || !dead_index(name, live, prefix) {
            continue;
        }
        if prefix.is_none() {
            erase_file(&mut dir.file(name, true, false)?)?;
        }
        fs::remove_file(entry.path())?;
    }
    dir.sync()?;
    Ok(())
}
