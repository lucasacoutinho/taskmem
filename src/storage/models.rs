use crate::{
    domain::{ModelRecord, RegisterPromotionMode, StoreError, StoreResult},
    platform::locks::arena_supported,
    storage::arena::{self, Slot},
};
use rusqlite::{Connection, OptionalExtension, Row, Transaction, params};
use std::path::Path;

fn record(row: &Row) -> rusqlite::Result<ModelRecord> {
    let config_index = row.as_ref().column_index("config")?;
    let config: String = row.get(config_index)?;
    Ok(ModelRecord {
        namespace: row.get("namespace")?,
        name: row.get("name")?,
        family: row.get("family")?,
        spec_hash: row.get("spec_hash")?,
        config: serde_json::from_str(&config).map_err(|e| {
            rusqlite::Error::FromSqlConversionFailure(
                config_index,
                rusqlite::types::Type::Text,
                Box::new(e),
            )
        })?,
        bits: row.get("bits")?,
        payload: row.get("payload")?,
        version: row.get("version")?,
        last_request: row.get("last_request")?,
        slot_index: row.get("slot_index")?,
    })
}
fn catalog(c: &Connection, ns: &str, name: &str) -> StoreResult<Option<ModelRecord>> {
    Ok(c.query_row(
        "SELECT *, (SELECT name FROM namespaces WHERE id=namespace_id) AS namespace FROM finite_models WHERE namespace_id=(SELECT id FROM namespaces WHERE name=?) AND name=?",
        params![ns, name],
        record,
    )
    .optional()?)
}
fn required(c: &Connection, ns: &str, name: &str) -> StoreResult<ModelRecord> {
    catalog(c, ns, name)?
        .ok_or_else(|| StoreError::invalid("Unknown finite model in this namespace"))
}
fn arena_path(path: Option<&Path>) -> StoreResult<&Path> {
    arena::ensure_supported()?;
    path.ok_or_else(|| StoreError::unsupported_arena("arena requires a file-backed store"))
}
fn authoritative(mut row: ModelRecord, path: Option<&Path>) -> StoreResult<ModelRecord> {
    if let Some(index) = row.slot_index {
        let selected = arena::read(arena_path(path)?, &row.namespace, index, row.bits)?;
        row.version = selected.slot.generation;
        row.payload = selected.slot.payload;
        // The arena retains only a truncated receipt. The SQL copy is obsolete.
        row.last_request = None;
    }
    Ok(row)
}
pub fn read(c: &Connection, path: Option<&Path>, ns: &str, name: &str) -> StoreResult<ModelRecord> {
    authoritative(required(c, ns, name)?, path)
}
pub fn list(
    c: &Connection,
    path: Option<&Path>,
    ns: &str,
    after: &str,
    limit: u32,
) -> StoreResult<Vec<ModelRecord>> {
    let mut stmt = c.prepare(
        "SELECT *, (SELECT name FROM namespaces WHERE id=namespace_id) AS namespace FROM finite_models WHERE namespace_id=(SELECT id FROM namespaces WHERE name=?) AND name>? ORDER BY name LIMIT ?",
    )?;
    stmt.query_map(params![ns, after, limit], record)?
        .map(|r| authoritative(r?, path))
        .collect()
}
fn eligible(mode: RegisterPromotionMode, path: Option<&Path>, row: &ModelRecord) -> bool {
    mode == RegisterPromotionMode::Auto
        && arena_supported()
        && path.is_some()
        && row.bits <= 256
        && matches!(row.family.as_str(), "register" | "machine")
}
/// The SQLite writer reservation survives the arena lock and publishes the synced pointer.
fn allocate(tx: &Transaction, path: &Path, row: &mut ModelRecord) -> StoreResult<()> {
    let highest: Option<u64> = tx.query_row(
        "SELECT MAX(slot_index) FROM finite_models WHERE namespace_id=(SELECT id FROM namespaces WHERE name=?)",
        [&row.namespace],
        |r| r.get(0),
    )?;
    let index = match highest {
        None => 0,
        Some(i) => i
            .checked_add(1)
            .ok_or_else(|| StoreError::record("arena exhausted"))?,
    };
    let slot = Slot {
        generation: row.version,
        payload: row.payload.clone(),
        receipt: arena::receipt(row.last_request.as_deref())?,
    };
    let _arena_lock = arena::initialize(
        path,
        &row.namespace,
        index,
        row.bits,
        &slot,
        highest.is_none(),
    )?;
    tx.execute(
        "UPDATE finite_models SET slot_index=? WHERE namespace_id=(SELECT id FROM namespaces WHERE name=?) AND name=? AND slot_index IS NULL",
        params![index, row.namespace, row.name],
    )?;
    row.slot_index = Some(index);
    Ok(())
}
pub fn create(
    c: &mut Connection,
    path: Option<&Path>,
    mode: RegisterPromotionMode,
    initial: &ModelRecord,
) -> StoreResult<(ModelRecord, bool)> {
    let tx = crate::storage::io::sqlite::writer(c)?;
    super::schema::intern(&tx, &initial.namespace)?;
    if let Some(prior) = catalog(&tx, &initial.namespace, &initial.name)? {
        if prior.spec_hash != initial.spec_hash {
            return Err(StoreError::conflict(
                "model name already identifies a different configuration",
            ));
        }
        return Ok((authoritative(prior, path)?, false));
    }
    if initial.slot_index.is_some() || initial.version != 0 || initial.last_request.is_some() {
        return Err(StoreError::invalid("invalid initial model record"));
    }
    tx.execute("INSERT INTO finite_models(namespace_id, name, family, spec_hash, config, bits, payload, version)
        VALUES((SELECT id FROM namespaces WHERE name=?), ?, ?, ?, ?, ?, ?, 0)",params![initial.namespace,initial.name,initial.family,initial.spec_hash,crate::features::digest::canonical_json(&initial.config)?,initial.bits,initial.payload])?;
    let mut row = initial.clone();
    if eligible(mode, path, &row) {
        allocate(&tx, path.unwrap(), &mut row)?;
    }
    tx.commit()?;
    Ok((row, true))
}
pub fn promote(c: &mut Connection, path: &Path, ns: &str, name: &str) -> StoreResult<Option<u64>> {
    let tx = crate::storage::io::sqlite::writer(c)?;
    let mut row = required(&tx, ns, name)?;
    if row.slot_index.is_some() {
        arena::ensure_supported()?;
        return Ok(row.slot_index);
    }
    if !eligible(RegisterPromotionMode::Auto, Some(path), &row) {
        return Ok(None);
    }
    allocate(&tx, path, &mut row)?;
    tx.commit()?;
    Ok(row.slot_index)
}

#[derive(Debug)]
pub struct Transition {
    pub payload: Vec<u8>,
    pub bits: u32,
}
#[expect(
    clippy::too_many_arguments,
    reason = "Preserve the public Rust calling convention for existing callers"
)]
pub fn advance(
    c: &mut Connection,
    path: Option<&Path>,
    mode: RegisterPromotionMode,
    ns: &str,
    name: &str,
    expected: u64,
    count: u64,
    request: &str,
    apply: impl FnOnce(&ModelRecord) -> StoreResult<Transition>,
) -> StoreResult<(ModelRecord, bool)> {
    arena::receipt(Some(request))?;
    let version = expected
        .checked_add(count)
        .filter(|v| count > 0 && *v <= i64::MAX as u64)
        .ok_or_else(|| StoreError::invalid("invalid model version or batch length"))?;
    let mut row = required(c, ns, name)?;
    if row.slot_index.is_none() {
        #[cfg(feature = "failpoints")]
        let _inverted = if crate::platform::failpoints::mutation(
            crate::platform::failpoints::Mutation::InvertLocks,
        ) {
            let dir = crate::storage::io::filesystem::SidecarDir::open(arena_path(path)?, false)?;
            Some(crate::platform::locks::ExclusiveFile::lock(dir.file(
                &arena::filename(ns),
                true,
                false,
            )?)?)
        } else {
            None
        };
        let tx = crate::storage::io::sqlite::writer(c)?;
        row = required(&tx, ns, name)?;
        if row.slot_index.is_none() {
            if eligible(mode, path, &row) {
                allocate(&tx, path.unwrap(), &mut row)?;
                tx.commit()?;
            } else {
                if row.version == version && row.last_request.as_deref() == Some(request) {
                    return Ok((row, true));
                }
                if row.version != expected {
                    return Err(StoreError::conflict("stale model version"));
                }
                let next = apply(&row)?;
                tx.execute(
                    "UPDATE finite_models SET payload=?, bits=?, version=?, last_request=?
                    WHERE namespace_id=(SELECT id FROM namespaces WHERE name=?) AND name=? AND slot_index IS NULL",
                    params![next.payload, next.bits, version, request, ns, name],
                )?;
                tx.commit()?;
                row.payload = next.payload;
                row.bits = next.bits;
                row.version = version;
                row.last_request = Some(request.into());
                return Ok((row, false));
            }
        }
    }
    let result = arena::advance(
        arena_path(path)?,
        ns,
        row.slot_index.unwrap(),
        row.bits,
        expected,
        count,
        request,
        |slot| {
            row.version = slot.generation;
            row.payload = slot.payload.clone();
            row.last_request = None;
            let next = apply(&row)?;
            if next.bits != row.bits {
                return Err(StoreError::invalid("arena payload width cannot change"));
            }
            Ok(next.payload)
        },
    )?;
    row.payload = result.slot.payload;
    row.version = result.slot.generation;
    row.last_request = None;
    Ok((row, result.duplicate))
}
