use crate::{
    domain::evidence::DIMENSION,
    features::vector::{encoder_fingerprint, version_for_fingerprint},
};
use crate::{
    domain::{
        StoreError, StoreResult,
        evidence::{APPLICATION_ID, COORDINATION_SCHEMA_VERSION, SCHEMA_VERSION},
    },
    features::digest::canonical_json,
};
use rusqlite::{Connection, OptionalExtension, TransactionBehavior, params};
use std::collections::HashSet;

// Canonical sqlite_schema definitions from tests/fixtures/schemas.json.
const OBJECTS: &[(&str, &str)] = &[
    (
        "namespaces",
        "CREATE TABLE namespaces(id INTEGER PRIMARY KEY AUTOINCREMENT, name TEXT NOT NULL UNIQUE)",
    ),
    (
        "event_vector_overrides",
        "CREATE TABLE event_vector_overrides(event_id INTEGER PRIMARY KEY REFERENCES events(id) ON DELETE CASCADE, vector BLOB NOT NULL)",
    ),
    (
        "event_fts",
        r#"CREATE VIRTUAL TABLE event_fts USING fts5(text, content='events', content_rowid='id')"#,
    ),
    (
        "event_fts_config",
        r#"CREATE TABLE 'event_fts_config'(k PRIMARY KEY, v) WITHOUT ROWID"#,
    ),
    (
        "event_fts_data",
        r#"CREATE TABLE 'event_fts_data'(id INTEGER PRIMARY KEY, block BLOB)"#,
    ),
    (
        "event_fts_docsize",
        r#"CREATE TABLE 'event_fts_docsize'(id INTEGER PRIMARY KEY, sz BLOB)"#,
    ),
    (
        "event_fts_idx",
        r#"CREATE TABLE 'event_fts_idx'(segid, term, pgno, PRIMARY KEY(segid, term)) WITHOUT ROWID"#,
    ),
    (
        "events",
        r#"CREATE TABLE events (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                namespace_id INTEGER NOT NULL REFERENCES namespaces(id), seq INTEGER NOT NULL,
                text TEXT NOT NULL, kind TEXT NOT NULL, fact_key TEXT,
                source TEXT, tags TEXT NOT NULL, pinned INTEGER NOT NULL,
                event_time REAL NOT NULL, created_at REAL NOT NULL,
                supersedes INTEGER REFERENCES events(id),
                idempotency_key TEXT, request_hash TEXT NOT NULL,
                feature_version TEXT NOT NULL,
                UNIQUE(namespace_id,seq), UNIQUE(namespace_id,idempotency_key))"#,
    ),
    (
        "fact_edits",
        r#"CREATE TABLE fact_edits (
                namespace_id INTEGER NOT NULL REFERENCES namespaces(id), revision INTEGER NOT NULL, edit_count INTEGER NOT NULL,
                source_seq INTEGER NOT NULL, PRIMARY KEY(namespace_id,revision))"#,
    ),
    (
        "facts",
        r#"CREATE TABLE facts (
                namespace_id INTEGER NOT NULL REFERENCES namespaces(id), fact_key TEXT NOT NULL,
                event_id INTEGER NOT NULL REFERENCES events(id),
                PRIMARY KEY(namespace_id,fact_key))"#,
    ),
    (
        "finite_models",
        r#"CREATE TABLE finite_models (
                namespace_id INTEGER NOT NULL REFERENCES namespaces(id), name TEXT NOT NULL, family TEXT NOT NULL, spec_hash TEXT NOT NULL,
                config TEXT NOT NULL, bits INTEGER NOT NULL, payload BLOB NOT NULL,
                version INTEGER NOT NULL, last_request TEXT, slot_index INTEGER,
                PRIMARY KEY(namespace_id,name))"#,
    ),
    (
        "lcode_checks",
        r#"CREATE TABLE lcode_checks (
                namespace_id INTEGER NOT NULL REFERENCES namespaces(id), thread TEXT NOT NULL, item TEXT NOT NULL, digest TEXT NOT NULL,
                progress TEXT NOT NULL, blocker TEXT, next_check TEXT, PRIMARY KEY(namespace_id,thread,item),
                FOREIGN KEY(namespace_id,thread) REFERENCES lcode_threads(namespace_id,thread) ON DELETE CASCADE)"#,
    ),
    (
        "lcode_replies",
        r#"CREATE TABLE lcode_replies (
                namespace_id INTEGER NOT NULL REFERENCES namespaces(id), thread TEXT NOT NULL, output_at INTEGER NOT NULL,
                PRIMARY KEY(namespace_id,thread))"#,
    ),
    (
        "lcode_retrieval",
        r#"CREATE TABLE lcode_retrieval (
                namespace_id INTEGER NOT NULL REFERENCES namespaces(id), thread TEXT NOT NULL, granularity TEXT NOT NULL
                CHECK(granularity IN ('messages','passages')), PRIMARY KEY(namespace_id,thread),
                FOREIGN KEY(namespace_id,thread) REFERENCES lcode_threads(namespace_id,thread) ON DELETE CASCADE)"#,
    ),
    (
        "lcode_threads",
        r#"CREATE TABLE lcode_threads (
                namespace_id INTEGER NOT NULL REFERENCES namespaces(id), thread TEXT NOT NULL, workspace TEXT NOT NULL,
                PRIMARY KEY(namespace_id,thread))"#,
    ),
    (
        "namespace_state",
        r#"CREATE TABLE namespace_state (
                namespace_id INTEGER PRIMARY KEY NOT NULL REFERENCES namespaces(id), revision INTEGER NOT NULL,
                state_version INTEGER NOT NULL, state_digest TEXT NOT NULL,
                active_count INTEGER NOT NULL)"#,
    ),
    (
        "profile_turns",
        r#"CREATE TABLE profile_turns (
                id INTEGER PRIMARY KEY, owner TEXT NOT NULL, conversation TEXT NOT NULL,
                turn_id TEXT NOT NULL, request_hash TEXT NOT NULL, events TEXT, pending TEXT,
                UNIQUE(owner,conversation,turn_id))"#,
    ),
    (
        "read_counts",
        r#"CREATE TABLE read_counts (
                namespace_id INTEGER NOT NULL REFERENCES namespaces(id), day TEXT NOT NULL, tool TEXT NOT NULL, repository TEXT,
                reads INTEGER NOT NULL, hits INTEGER NOT NULL, last_at REAL NOT NULL,
                PRIMARY KEY(namespace_id,day,tool))"#,
    ),
    (
        "recall_feedback_v1",
        r#"CREATE TABLE recall_feedback_v1 (
                id INTEGER PRIMARY KEY, namespace_id INTEGER NOT NULL REFERENCES namespaces(id), observation_key TEXT NOT NULL,
                request_hash TEXT NOT NULL, target_seq INTEGER, hybrid INTEGER NOT NULL, lexical INTEGER NOT NULL,
                metric INTEGER NOT NULL, UNIQUE(namespace_id,observation_key))"#,
    ),
    (
        "snapshots",
        r#"CREATE TABLE snapshots (
                namespace_id INTEGER PRIMARY KEY NOT NULL REFERENCES namespaces(id), revision INTEGER NOT NULL,
                state_version INTEGER NOT NULL DEFAULT 0, state_digest TEXT NOT NULL DEFAULT '',
                feature_version TEXT NOT NULL, format_version INTEGER NOT NULL DEFAULT 0,
                sidecar_relpath TEXT, file_bytes INTEGER NOT NULL DEFAULT 0,
                file_sha256 TEXT NOT NULL DEFAULT '', summary_json TEXT NOT NULL DEFAULT '{}',
                data BLOB, created_at REAL NOT NULL)"#,
    ),
    (
        "summaries",
        r#"CREATE TABLE summaries (
                namespace_id INTEGER NOT NULL REFERENCES namespaces(id), lo INTEGER NOT NULL, hi INTEGER NOT NULL,
                text TEXT NOT NULL, source_digest TEXT NOT NULL, updated_at REAL NOT NULL,
                PRIMARY KEY(namespace_id,lo,hi))"#,
    ),
    (
        "events_priority",
        "CREATE INDEX events_priority ON events(namespace_id,pinned DESC,seq DESC) WHERE kind='fact' OR pinned",
    ),
    (
        "summaries_by_end",
        "CREATE INDEX summaries_by_end ON summaries(namespace_id,hi DESC,lo)",
    ),
    (
        "events_scope_key",
        r#"CREATE INDEX events_scope_key ON events(namespace_id,fact_key)"#,
    ),
    (
        "events_scope_key_revision",
        r#"CREATE INDEX events_scope_key_revision ON events(namespace_id,fact_key,seq DESC)"#,
    ),
    (
        "events_scope_time",
        r#"CREATE INDEX events_scope_time ON events(namespace_id,event_time)"#,
    ),
    (
        "events_successor",
        r#"CREATE INDEX events_successor ON events(namespace_id,supersedes,seq)"#,
    ),
    (
        "finite_models_slot",
        r#"CREATE UNIQUE INDEX finite_models_slot
                ON finite_models(namespace_id,slot_index) WHERE slot_index IS NOT NULL"#,
    ),
    (
        "profile_conversation",
        r#"CREATE INDEX profile_conversation
                ON profile_turns(owner,conversation,id)"#,
    ),
    (
        "profile_events_by_owner",
        r#"CREATE INDEX profile_events_by_owner
                ON profile_turns(owner,id) WHERE events IS NOT NULL"#,
    ),
    (
        "recall_feedback_recent",
        r#"CREATE INDEX recall_feedback_recent
                ON recall_feedback_v1(namespace_id,id)"#,
    ),
    (
        "finite_models_arena_authority",
        r#"CREATE TRIGGER finite_models_arena_authority
                BEFORE UPDATE OF payload,bits,version,last_request ON finite_models
                WHEN OLD.slot_index IS NOT NULL
                BEGIN SELECT RAISE(ABORT, 'finite model state is stored in the register arena'); END"#,
    ),
];
// Ephemeral coordination state. It is excluded from FTS, archive export, summaries and wake.
// Released rows keep their scope's last fencing epoch so later grants move past it.
const COORDINATION_OBJECTS: &[(&str, &str)] = &[
    (
        "coordination_leases",
        r#"CREATE TABLE coordination_leases (
                namespace_id INTEGER NOT NULL REFERENCES namespaces(id), scope TEXT NOT NULL,
                holder TEXT, epoch INTEGER NOT NULL CHECK(epoch > 0),
                acquired_at_ms INTEGER, expires_at_ms INTEGER, metadata TEXT,
                PRIMARY KEY(namespace_id, scope)) WITHOUT ROWID"#,
    ),
    (
        "coordination_leases_holder",
        r#"CREATE INDEX coordination_leases_holder
                ON coordination_leases(namespace_id, holder) WHERE holder IS NOT NULL"#,
    ),
];
const V4_OBJECTS: &[(&str, &str)] = &[
    (
        "event_fts",
        r#"CREATE VIRTUAL TABLE event_fts USING fts5(text,namespace UNINDEXED)"#,
    ),
    (
        "event_fts_config",
        r#"CREATE TABLE 'event_fts_config'(k PRIMARY KEY, v) WITHOUT ROWID"#,
    ),
    (
        "event_fts_content",
        r#"CREATE TABLE 'event_fts_content'(id INTEGER PRIMARY KEY, c0, c1)"#,
    ),
    (
        "event_fts_data",
        r#"CREATE TABLE 'event_fts_data'(id INTEGER PRIMARY KEY, block BLOB)"#,
    ),
    (
        "event_fts_docsize",
        r#"CREATE TABLE 'event_fts_docsize'(id INTEGER PRIMARY KEY, sz BLOB)"#,
    ),
    (
        "event_fts_idx",
        r#"CREATE TABLE 'event_fts_idx'(segid, term, pgno, PRIMARY KEY(segid, term)) WITHOUT ROWID"#,
    ),
    (
        "events",
        r#"CREATE TABLE events (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                namespace TEXT NOT NULL, seq INTEGER NOT NULL,
                text TEXT NOT NULL, kind TEXT NOT NULL, fact_key TEXT,
                source TEXT, tags TEXT NOT NULL, pinned INTEGER NOT NULL,
                event_time REAL NOT NULL, created_at REAL NOT NULL,
                supersedes INTEGER REFERENCES events(id),
                idempotency_key TEXT, request_hash TEXT NOT NULL,
                vector BLOB NOT NULL, feature_version TEXT NOT NULL,
                UNIQUE(namespace,seq), UNIQUE(namespace,idempotency_key))"#,
    ),
    (
        "fact_edits",
        r#"CREATE TABLE fact_edits (
                namespace TEXT NOT NULL, revision INTEGER NOT NULL, edit_count INTEGER NOT NULL,
                source_seq INTEGER NOT NULL, PRIMARY KEY(namespace,revision))"#,
    ),
    (
        "facts",
        r#"CREATE TABLE facts (
                namespace TEXT NOT NULL, fact_key TEXT NOT NULL,
                event_id INTEGER NOT NULL REFERENCES events(id),
                PRIMARY KEY(namespace,fact_key))"#,
    ),
    (
        "finite_models",
        r#"CREATE TABLE finite_models (
                namespace TEXT NOT NULL, name TEXT NOT NULL, family TEXT NOT NULL, spec_hash TEXT NOT NULL,
                config TEXT NOT NULL, bits INTEGER NOT NULL, payload BLOB NOT NULL,
                version INTEGER NOT NULL, last_request TEXT, slot_index INTEGER,
                PRIMARY KEY(namespace,name))"#,
    ),
    (
        "lcode_checks",
        r#"CREATE TABLE lcode_checks (
                namespace TEXT NOT NULL, thread TEXT NOT NULL, item TEXT NOT NULL, digest TEXT NOT NULL,
                progress TEXT NOT NULL, blocker TEXT, next_check TEXT, PRIMARY KEY(namespace,thread,item),
                FOREIGN KEY(namespace,thread) REFERENCES lcode_threads(namespace,thread) ON DELETE CASCADE)"#,
    ),
    (
        "lcode_replies",
        r#"CREATE TABLE lcode_replies (
                namespace TEXT NOT NULL, thread TEXT NOT NULL, output_at INTEGER NOT NULL,
                PRIMARY KEY(namespace,thread))"#,
    ),
    (
        "lcode_retrieval",
        r#"CREATE TABLE lcode_retrieval (
                namespace TEXT NOT NULL, thread TEXT NOT NULL, granularity TEXT NOT NULL
                CHECK(granularity IN ('messages','passages')), PRIMARY KEY(namespace,thread),
                FOREIGN KEY(namespace,thread) REFERENCES lcode_threads(namespace,thread) ON DELETE CASCADE)"#,
    ),
    (
        "lcode_threads",
        r#"CREATE TABLE lcode_threads (
                namespace TEXT NOT NULL, thread TEXT NOT NULL, workspace TEXT NOT NULL,
                PRIMARY KEY(namespace,thread))"#,
    ),
    (
        "namespace_state",
        r#"CREATE TABLE namespace_state (
                namespace TEXT PRIMARY KEY, revision INTEGER NOT NULL,
                state_version INTEGER NOT NULL, state_digest TEXT NOT NULL,
                active_count INTEGER NOT NULL)"#,
    ),
    (
        "profile_turns",
        r#"CREATE TABLE profile_turns (
                id INTEGER PRIMARY KEY, owner TEXT NOT NULL, conversation TEXT NOT NULL,
                turn_id TEXT NOT NULL, request_hash TEXT NOT NULL, events TEXT, pending TEXT,
                UNIQUE(owner,conversation,turn_id))"#,
    ),
    (
        "read_counts",
        r#"CREATE TABLE read_counts (
                namespace TEXT NOT NULL, day TEXT NOT NULL, tool TEXT NOT NULL, repository TEXT,
                reads INTEGER NOT NULL, hits INTEGER NOT NULL, last_at REAL NOT NULL,
                PRIMARY KEY(namespace,day,tool))"#,
    ),
    (
        "recall_feedback_v1",
        r#"CREATE TABLE recall_feedback_v1 (
                id INTEGER PRIMARY KEY, namespace TEXT NOT NULL, observation_key TEXT NOT NULL,
                request_hash TEXT NOT NULL, target_seq INTEGER, hybrid INTEGER NOT NULL, lexical INTEGER NOT NULL,
                metric INTEGER NOT NULL, UNIQUE(namespace,observation_key))"#,
    ),
    (
        "snapshots",
        r#"CREATE TABLE snapshots (
                namespace TEXT PRIMARY KEY, revision INTEGER NOT NULL,
                state_version INTEGER NOT NULL DEFAULT 0, state_digest TEXT NOT NULL DEFAULT '',
                feature_version TEXT NOT NULL, format_version INTEGER NOT NULL DEFAULT 0,
                sidecar_relpath TEXT, file_bytes INTEGER NOT NULL DEFAULT 0,
                file_sha256 TEXT NOT NULL DEFAULT '', summary_json TEXT NOT NULL DEFAULT '{}',
                data BLOB, created_at REAL NOT NULL)"#,
    ),
    (
        "summaries",
        r#"CREATE TABLE summaries (
                namespace TEXT NOT NULL, lo INTEGER NOT NULL, hi INTEGER NOT NULL,
                text TEXT NOT NULL, source_digest TEXT NOT NULL, updated_at REAL NOT NULL,
                PRIMARY KEY(namespace,lo,hi))"#,
    ),
    (
        "events_scope_key",
        r#"CREATE INDEX events_scope_key ON events(namespace,fact_key)"#,
    ),
    (
        "events_scope_key_revision",
        r#"CREATE INDEX events_scope_key_revision ON events(namespace,fact_key,seq DESC)"#,
    ),
    (
        "events_scope_time",
        r#"CREATE INDEX events_scope_time ON events(namespace,event_time)"#,
    ),
    (
        "events_successor",
        r#"CREATE INDEX events_successor ON events(namespace,supersedes,seq)"#,
    ),
    (
        "finite_models_slot",
        r#"CREATE UNIQUE INDEX finite_models_slot
                ON finite_models(namespace,slot_index) WHERE slot_index IS NOT NULL"#,
    ),
    (
        "profile_conversation",
        r#"CREATE INDEX profile_conversation
                ON profile_turns(owner,conversation,id)"#,
    ),
    (
        "profile_events_by_owner",
        r#"CREATE INDEX profile_events_by_owner
                ON profile_turns(owner,id) WHERE events IS NOT NULL"#,
    ),
    (
        "recall_feedback_recent",
        r#"CREATE INDEX recall_feedback_recent
                ON recall_feedback_v1(namespace,id)"#,
    ),
    (
        "finite_models_arena_authority",
        r#"CREATE TRIGGER finite_models_arena_authority
                BEFORE UPDATE OF payload,bits,version,last_request ON finite_models
                WHEN OLD.slot_index IS NOT NULL
                BEGIN SELECT RAISE(ABORT, 'finite model state is stored in the register arena'); END"#,
    ),
];
const HISTORICAL: &[(&str, &str)] = &[
    (
        "snapshots",
        r#"CREATE TABLE snapshots (
                namespace TEXT PRIMARY KEY, revision INTEGER NOT NULL,
                feature_version TEXT NOT NULL, data TEXT NOT NULL, created_at REAL NOT NULL)"#,
    ),
    (
        "finite_models",
        r#"CREATE TABLE finite_models (
                namespace TEXT NOT NULL, name TEXT NOT NULL, family TEXT NOT NULL, spec_hash TEXT NOT NULL,
                config TEXT NOT NULL, bits INTEGER NOT NULL, payload BLOB NOT NULL,
                version INTEGER NOT NULL, last_request TEXT, PRIMARY KEY(namespace,name))"#,
    ),
];
// SQLite preserves the historical column affinities and formatting after ALTER TABLE.
const UPGRADED: &[(&str, &str)] = &[
    (
        "events",
        r#"CREATE TABLE events (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                namespace TEXT NOT NULL, seq INTEGER NOT NULL,
                text TEXT NOT NULL, kind TEXT NOT NULL, fact_key TEXT,
                source TEXT, tags TEXT NOT NULL, pinned INTEGER NOT NULL,
                event_time REAL NOT NULL, created_at REAL NOT NULL,
                supersedes INTEGER REFERENCES events(id),
                idempotency_key TEXT, request_hash TEXT NOT NULL,
                vector TEXT NOT NULL, feature_version TEXT NOT NULL,
                UNIQUE(namespace,seq), UNIQUE(namespace,idempotency_key))"#,
    ),
    (
        "snapshots",
        r#"CREATE TABLE snapshots (
                namespace TEXT PRIMARY KEY, revision INTEGER NOT NULL,
                feature_version TEXT NOT NULL, data TEXT NOT NULL, created_at REAL NOT NULL, state_version INTEGER NOT NULL DEFAULT 0, state_digest TEXT NOT NULL DEFAULT '', format_version INTEGER NOT NULL DEFAULT 0, sidecar_relpath TEXT, file_bytes INTEGER NOT NULL DEFAULT 0, file_sha256 TEXT NOT NULL DEFAULT '', summary_json TEXT NOT NULL DEFAULT '{}')"#,
    ),
    (
        "finite_models",
        r#"CREATE TABLE finite_models (
                namespace TEXT NOT NULL, name TEXT NOT NULL, family TEXT NOT NULL, spec_hash TEXT NOT NULL,
                config TEXT NOT NULL, bits INTEGER NOT NULL, payload BLOB NOT NULL,
                version INTEGER NOT NULL, last_request TEXT, slot_index INTEGER, PRIMARY KEY(namespace,name))"#,
    ),
];
const SNAPSHOT_ADDITIONS: &[&str] = &[
    "state_version INTEGER NOT NULL DEFAULT 0",
    "state_digest TEXT NOT NULL DEFAULT ''",
    "format_version INTEGER NOT NULL DEFAULT 0",
    "sidecar_relpath TEXT",
    "file_bytes INTEGER NOT NULL DEFAULT 0",
    "file_sha256 TEXT NOT NULL DEFAULT ''",
    "summary_json TEXT NOT NULL DEFAULT '{}'",
];

pub(crate) fn inspect(conn: &Connection) -> StoreResult<(i32, HashSet<String>)> {
    let app: i32 = conn.pragma_query_value(None, "application_id", |r| r.get(0))?;
    let version: i32 = conn.pragma_query_value(None, "user_version", |r| r.get(0))?;
    let legacy = if version < 4 { HISTORICAL } else { &[] };
    let coordination = if version == COORDINATION_SCHEMA_VERSION {
        COORDINATION_OBJECTS
    } else {
        &[]
    };
    let mut names = HashSet::new();
    let mut stmt = conn.prepare("SELECT name,sql FROM sqlite_master WHERE sql IS NOT NULL")?;
    let mut rows = stmt.query([])?;
    while let Some(row) = rows.next()? {
        let name: String = row.get(0)?;
        let sql: String = row.get(1)?;
        let allowed = match name.as_str() {
            "sqlite_sequence" => sql == "CREATE TABLE sqlite_sequence(name,seq)",
            "sqlite_stat1" => sql == "CREATE TABLE sqlite_stat1(tbl,idx,stat)",
            "sqlite_stat4" => sql == "CREATE TABLE sqlite_stat4(tbl,idx,neq,nlt,ndlt,sample)",
            _ => (if version >= 5 { OBJECTS } else { V4_OBJECTS })
                .iter()
                .chain(if version >= 5 { &[][..] } else { UPGRADED })
                .chain(coordination)
                .chain(legacy)
                .any(|&(n, s)| {
                    name == n && sql.split_ascii_whitespace().eq(s.split_ascii_whitespace())
                }),
        };
        if !allowed {
            return Err(StoreError::schema(format!(
                "unrecognized TaskMem schema object {name}"
            )));
        }
        names.insert(name);
    }
    if app != APPLICATION_ID && !(app == 0 && version == 0 && names.is_empty()) {
        return Err(StoreError::schema(
            "this file belongs to another application",
        ));
    }
    if !(0..=COORDINATION_SCHEMA_VERSION).contains(&version) {
        return Err(StoreError::schema(format!(
            "unsupported TaskMem schema version {version}"
        )));
    }
    if version > 0 && !names.contains("events") {
        return Err(StoreError::schema("missing events table"));
    }
    if version >= 4
        && (if version >= 5 { OBJECTS } else { V4_OBJECTS })
            .iter()
            .chain(coordination)
            .any(|(n, _)| !names.contains(*n))
    {
        return Err(StoreError::schema("incomplete TaskMem database"));
    }
    Ok((version, names))
}
pub(crate) fn columns(conn: &Connection, table: &str) -> StoreResult<HashSet<String>> {
    let mut stmt = conn.prepare("SELECT name FROM pragma_table_info(?)")?;
    Ok(stmt
        .query_map([table], |r| r.get(0))?
        .collect::<rusqlite::Result<_>>()?)
}

pub fn namespace_encoder(conn: &Connection, ns: &str) -> StoreResult<String> {
    let first: Option<String> = conn
        .query_row(
            "SELECT feature_version FROM events WHERE namespace_id=(SELECT id FROM namespaces WHERE name=?) ORDER BY seq LIMIT 1",
            [ns],
            |r| r.get(0),
        )
        .optional()?;
    match first {
        Some(encoder) => {
            version_for_fingerprint(DIMENSION, &encoder)
                .map_err(|e| StoreError::schema(e.message))?;
            Ok(encoder)
        }
        None => encoder_fingerprint(DIMENSION),
    }
}
pub fn verify_namespace_encoder(conn: &Connection, ns: &str, expected: &str) -> StoreResult<()> {
    let mismatch: bool = conn.query_row(
        "SELECT EXISTS(SELECT 1 FROM events WHERE namespace_id=(SELECT id FROM namespaces WHERE name=?) AND feature_version!=?)",
        params![ns, expected],
        |r| r.get(0),
    )?;
    if mismatch {
        return Err(StoreError::schema(
            "Feature encoder changed for this namespace; re-embed before retrieval",
        ));
    }
    Ok(())
}
fn backfill(conn: &Connection) -> StoreResult<()> {
    let mut missing=conn.prepare("SELECT DISTINCT e.namespace FROM events e LEFT JOIN namespace_state s ON s.namespace=e.namespace WHERE s.namespace IS NULL")?;
    let names = missing
        .query_map([], |r| r.get::<_, String>(0))?
        .collect::<rusqlite::Result<Vec<_>>>()?;
    for ns in names {
        let mut rows =
            conn.prepare("SELECT id,request_hash FROM events WHERE namespace=? ORDER BY seq")?;
        use sha2::{Digest, Sha256};
        let mut hash = Sha256::new();
        hash.update(b"[");
        let mut records = rows.query([&ns])?;
        let mut first = true;
        while let Some(r) = records.next()? {
            if !first {
                hash.update(b",");
            }
            first = false;
            hash.update(canonical_json(&serde_json::json!([
                r.get::<_, i64>(0)?,
                r.get::<_, String>(1)?
            ]))?);
        }
        hash.update(b"]");
        let digest = hex::encode(hash.finalize());
        conn.execute("INSERT INTO namespace_state(namespace,revision,state_version,state_digest,active_count)
            SELECT ?1,MAX(seq),1,?2,(SELECT COUNT(*) FROM events e LEFT JOIN facts f ON f.namespace=e.namespace AND f.fact_key=e.fact_key
            WHERE e.namespace=?1 AND e.kind!='redacted' AND (e.kind!='fact' OR f.event_id=e.id)) FROM events WHERE namespace=?1",params![ns,digest])?;
    }
    Ok(())
}
pub(crate) const SCOPED_TABLES: &[&str] = &[
    "events",
    "facts",
    "fact_edits",
    "summaries",
    "read_counts",
    "recall_feedback_v1",
    "snapshots",
    "namespace_state",
    "finite_models",
    "lcode_threads",
    "lcode_retrieval",
    "lcode_checks",
    "lcode_replies",
];

pub(crate) fn intern(conn: &Connection, ns: &str) -> StoreResult<()> {
    conn.execute("INSERT INTO namespaces(name) SELECT ?1 WHERE NOT EXISTS(SELECT 1 FROM namespaces WHERE name=?1)", [ns])?;
    Ok(())
}

fn migrate_v4(c: &Connection) -> StoreResult<()> {
    c.execute_batch("PRAGMA defer_foreign_keys=ON; DROP TABLE event_fts")?;
    for &(name, sql) in V4_OBJECTS {
        if sql.starts_with("CREATE INDEX") || sql.starts_with("CREATE UNIQUE INDEX") {
            c.execute_batch(&format!("DROP INDEX {name}"))?;
        } else if sql.starts_with("CREATE TRIGGER") {
            c.execute_batch(&format!("DROP TRIGGER {name}"))?;
        }
    }
    for table in SCOPED_TABLES {
        c.execute_batch(&format!("ALTER TABLE {table} RENAME TO legacy_{table}"))?;
    }
    for &(name, sql) in OBJECTS {
        if name != "profile_turns" && !name.starts_with("event_fts_") {
            c.execute_batch(sql)?;
        }
    }
    let names = SCOPED_TABLES
        .iter()
        .map(|table| format!("SELECT namespace FROM legacy_{table}"))
        .collect::<Vec<_>>()
        .join(" UNION ");
    c.execute_batch(&format!(
        "INSERT INTO namespaces(name) {names} ORDER BY namespace"
    ))?;
    let mut columns = c.prepare("SELECT name FROM pragma_table_info(?) ORDER BY cid")?;
    for table in SCOPED_TABLES {
        let cols = columns
            .query_map([table], |r| r.get::<_, String>(0))?
            .collect::<rusqlite::Result<Vec<_>>>()?;
        let projection = cols
            .iter()
            .map(|col| {
                if col == "namespace_id" {
                    "n.id".into()
                } else {
                    format!("old.{col}")
                }
            })
            .collect::<Vec<_>>()
            .join(",");
        c.execute_batch(&format!("INSERT INTO {table} SELECT {projection} FROM legacy_{table} old JOIN namespaces n ON n.name=old.namespace"))?;
    }
    let mut stmt = c.prepare("SELECT id,text,vector,feature_version FROM legacy_events")?;
    let mut rows = stmt.query([])?;
    let mut overrides = c.prepare("INSERT INTO event_vector_overrides VALUES(?,?)")?;
    let mut encoders = std::collections::HashMap::new();
    use crate::features::vector::{
        decode_vector_le, embed_for_version, encode_vector_le, validate_vector,
    };
    while let Some(row) = rows.next()? {
        let fingerprint: String = row.get(3)?;
        let version = if let Some(version) = encoders.get(&fingerprint) {
            *version
        } else {
            let version = version_for_fingerprint(DIMENSION, &fingerprint)?;
            encoders.insert(fingerprint, version);
            version
        };
        let regenerated = encode_vector_le(&embed_for_version(
            &row.get::<_, String>(1)?,
            DIMENSION,
            version,
        )?);
        let original = match row.get_ref(2)? {
            rusqlite::types::ValueRef::Blob(b) => std::borrow::Cow::Borrowed(b),
            rusqlite::types::ValueRef::Text(b) => {
                let v: Vec<f64> = serde_json::from_slice(b)?;
                validate_vector(&v, Some(DIMENSION))?;
                std::borrow::Cow::Owned(encode_vector_le(&v))
            }
            _ => return Err(StoreError::record("invalid legacy vector")),
        };
        if regenerated.as_slice() != original.as_ref() {
            decode_vector_le(&original, DIMENSION)?;
            overrides.execute(params![row.get::<_, i64>(0)?, original.as_ref()])?;
        }
    }
    drop(rows);
    drop(stmt);
    drop(overrides);
    // Preserve the AUTOINCREMENT high-water mark even if earlier IDs were deleted.
    c.execute_batch("INSERT INTO sqlite_sequence(name,seq)
        SELECT 'events',seq FROM sqlite_sequence WHERE name='legacy_events' AND NOT EXISTS(SELECT 1 FROM sqlite_sequence WHERE name='events');
        UPDATE sqlite_sequence SET seq=max(seq,(SELECT seq FROM sqlite_sequence WHERE name='legacy_events')) WHERE name='events' AND EXISTS(SELECT 1 FROM sqlite_sequence WHERE name='legacy_events')")?;
    for table in SCOPED_TABLES.iter().rev() {
        c.execute_batch(&format!("DROP TABLE legacy_{table}"))?;
    }
    c.execute_batch(
        "INSERT INTO event_fts(rowid,text) SELECT id,text FROM events WHERE kind!='redacted'",
    )?;
    Ok(())
}

fn current(version: i32) -> bool {
    version == SCHEMA_VERSION || version == COORDINATION_SCHEMA_VERSION
}

/// Reports whether the database holds the coordination lease table.
pub(crate) fn has_coordination(conn: &Connection) -> StoreResult<bool> {
    let version: i32 = conn.pragma_query_value(None, "user_version", |r| r.get(0))?;
    Ok(version == COORDINATION_SCHEMA_VERSION)
}

/// Adds the coordination lease table inside the caller's writer transaction.
pub(crate) fn ensure_coordination(tx: &Connection) -> StoreResult<()> {
    if has_coordination(tx)? {
        return Ok(());
    }
    for &(_, sql) in COORDINATION_OBJECTS {
        tx.execute_batch(sql)?;
    }
    tx.pragma_update(None, "user_version", COORDINATION_SCHEMA_VERSION)?;
    Ok(())
}

pub fn initialize(
    conn: &mut Connection,
    ns: &str,
    encoder: Option<&str>,
    writable: bool,
) -> StoreResult<()> {
    conn.pragma_update(None, "trusted_schema", false)?;
    {
        let tx = conn.transaction()?;
        let (version, _) = inspect(&tx)?;
        if current(version) {
            let current = namespace_encoder(&tx, ns)?;
            verify_namespace_encoder(&tx, ns, encoder.unwrap_or(&current))?;
            return Ok(());
        }
    }
    if !writable {
        return Err(StoreError::schema(
            "schema migration requires a writable connection",
        ));
    }
    let tx = conn.transaction_with_behavior(TransactionBehavior::Immediate)?;
    let (version, names) = inspect(&tx)?;
    if current(version) {
        let current = namespace_encoder(&tx, ns)?;
        return verify_namespace_encoder(&tx, ns, encoder.unwrap_or(&current));
    }
    if names.is_empty() {
        for &(name, sql) in OBJECTS {
            if !name.starts_with("event_fts_") {
                tx.execute_batch(sql)?;
            }
        }
    } else {
        if names.contains("snapshots") {
            let cols = columns(&tx, "snapshots")?;
            for spec in SNAPSHOT_ADDITIONS {
                if !cols.contains(spec.split_once(' ').unwrap().0) {
                    tx.execute_batch(&format!("ALTER TABLE snapshots ADD COLUMN {spec}"))?;
                }
            }
        }
        if names.contains("finite_models") && !columns(&tx, "finite_models")?.contains("slot_index")
        {
            tx.execute_batch("ALTER TABLE finite_models ADD COLUMN slot_index INTEGER")?;
        }
        for &(name, sql) in V4_OBJECTS {
            if name.starts_with("event_fts_") || names.contains(name) {
                continue;
            }
            tx.execute_batch(sql)?;
        }
        if !names.contains("event_fts") {
            tx.execute_batch("INSERT INTO event_fts(rowid,text,namespace) SELECT id,text,namespace FROM events WHERE kind!='redacted'")?;
        }
        backfill(&tx)?;
        migrate_v4(&tx)?;
    }
    let current = namespace_encoder(&tx, ns)?;
    verify_namespace_encoder(&tx, ns, encoder.unwrap_or(&current))?;
    tx.pragma_update(None, "application_id", APPLICATION_ID)?;
    tx.pragma_update(None, "user_version", SCHEMA_VERSION)?;
    tx.commit()?;
    if !names.is_empty() {
        // Reclaim pages from the retired tables after the logical migration commits.
        // If an existing reader delays reclamation, scrub can finish it later.
        if let Err(e) = conn.execute_batch("VACUUM")
            && !matches!(
                e.sqlite_error_code(),
                Some(rusqlite::ErrorCode::DatabaseBusy | rusqlite::ErrorCode::DatabaseLocked)
            )
        {
            return Err(StoreError::from(e).with_unknown_outcome());
        }
    }
    let _: String = conn.pragma_update_and_check(None, "journal_mode", "WAL", |r| r.get(0))?;
    Ok(())
}
