//! When a namespace's sidecar metric snapshot is rebuilt without an explicit `consolidate`.
//!
//! The policy reads only the committed `namespace_state` and `snapshots` rows, so every
//! process that writes the namespace shares one throttle. A rebuild is the ordinary
//! `consolidate` with the CLI defaults: it reads sources in a short transaction, trains
//! without one, and publishes under the existing source-revision check.
use super::Store;
use crate::{
    domain::StoreResult,
    storage::{events, schema},
};
use rusqlite::OptionalExtension;

/// Clusters, seed and epochs of the CLI's `consolidate` defaults.
const BUILD: (usize, i64, usize) = (8, 0, 3);

/// Thresholds that make a namespace's metric snapshot due for a rebuild.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct RefreshPolicy {
    /// Source-state changes since the snapshot that make it due at once.
    pub max_pending_changes: u64,
    /// Seconds after a snapshot was built at which any later change makes it due. A
    /// namespace without a snapshot counts from its first source.
    pub max_dirty_seconds: f64,
}

impl Default for RefreshPolicy {
    fn default() -> Self {
        Self {
            max_pending_changes: 32,
            max_dirty_seconds: 600.,
        }
    }
}

/// What [`Store::refresh_metric_snapshot`] did.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RefreshOutcome {
    /// The snapshot is fresh or within the policy's thresholds.
    NotDue,
    /// The store is read-only.
    ReadOnly,
    /// A snapshot for this source revision was published.
    Published { source_revision: i64 },
    /// Sources changed during the build. Nothing was published.
    Superseded,
}

impl Store {
    /// Whether `policy` asks for a rebuild of this namespace's metric snapshot now.
    pub fn metric_refresh_due(&self, policy: &RefreshPolicy) -> StoreResult<bool> {
        let tx = self.conn.unchecked_transaction()?;
        let ns = &self.namespace;
        let state = events::namespace_state(&tx, ns)?;
        if state.state_version == 0 {
            return Ok(false);
        }
        let encoder = schema::namespace_encoder(&tx, ns)?;
        let built = tx
            .query_row(
                "SELECT format_version,state_version,state_digest,feature_version,created_at
                FROM snapshots
                WHERE namespace_id=(SELECT id FROM namespaces WHERE name=?)",
                [ns],
                |r| {
                    Ok((
                        r.get::<_, i64>(0)?,
                        r.get::<_, i64>(1)?,
                        r.get::<_, String>(2)?,
                        r.get::<_, String>(3)?,
                        r.get::<_, f64>(4)?,
                    ))
                },
            )
            .optional()?;
        let (built_version, dirty_since) = match built {
            Some((format, version, digest, feature, created_at)) => {
                if format != 2 || feature != encoder || version > state.state_version {
                    return Ok(true);
                }
                if version == state.state_version {
                    return Ok(digest != state.state_digest);
                }
                (version, created_at)
            }
            None => {
                let first = tx
                    .query_row(
                        "SELECT created_at FROM events
                        WHERE namespace_id=(SELECT id FROM namespaces WHERE name=?)
                        ORDER BY seq LIMIT 1",
                        [ns],
                        |r| r.get::<_, f64>(0),
                    )
                    .optional()?;
                let Some(first) = first else {
                    return Ok(false);
                };
                (0, first)
            }
        };
        let pending = u64::try_from(state.state_version - built_version).unwrap_or(u64::MAX);
        Ok(pending >= policy.max_pending_changes
            || (self.clock)() - dirty_since >= policy.max_dirty_seconds)
    }

    /// Rebuild this namespace's metric snapshot with the `consolidate` defaults when
    /// `policy` says it is due. `cancelled` is polled between training batches and before
    /// publication; a cancelled build returns `deadline_exceeded` and publishes nothing.
    pub fn refresh_metric_snapshot(
        &mut self,
        policy: &RefreshPolicy,
        cancelled: &dyn Fn() -> bool,
    ) -> StoreResult<RefreshOutcome> {
        if self.writable().is_err() {
            return Ok(RefreshOutcome::ReadOnly);
        }
        if !self.metric_refresh_due(policy)? {
            return Ok(RefreshOutcome::NotDue);
        }
        let (k, seed, epochs) = BUILD;
        let out = self.consolidate_until(k, seed, epochs, cancelled)?;
        Ok(if out["published"] == true {
            RefreshOutcome::Published {
                source_revision: out["source_revision"]
                    .as_i64()
                    .expect("consolidate reports its source revision"),
            }
        } else {
            RefreshOutcome::Superseded
        })
    }
}
