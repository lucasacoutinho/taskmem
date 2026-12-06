//! Session-local recall trace. A resident MCP process remembers recent wake and
//! recall matches and, when that session later reads one of those sources, records
//! the same feedback row `learn_recall` would have written.

use super::{Store, store::now};
use crate::{features::digest::json_digest, storage::events};
use serde_json::{Value, json};
use std::{collections::VecDeque, sync::Mutex};

pub(crate) const TRACE_CAPACITY: usize = 32;

#[derive(Clone, Debug)]
struct TracedQuery {
    namespace: String,
    query: String,
    limit: usize,
    budget_chars: usize,
    history: bool,
    demand_decay: String,
    demand_context: String,
    seqs: Vec<i64>,
    revision: i64,
    observed_at: f64,
}

impl TracedQuery {
    fn same_request(&self, other: &Self) -> bool {
        self.namespace == other.namespace
            && self.query == other.query
            && self.limit == other.limit
            && self.budget_chars == other.budget_chars
            && self.history == other.history
            && self.demand_decay == other.demand_decay
            && self.demand_context == other.demand_context
    }
}

#[derive(Clone, Debug)]
pub(crate) struct PassiveLabel {
    pub query: String,
    pub seq: i64,
    pub observation_id: String,
    pub limit: usize,
    pub budget_chars: usize,
    pub history: bool,
    pub demand_decay: String,
    pub demand_context: String,
}

impl PassiveLabel {
    fn from_entry(entry: &TracedQuery, seq: i64) -> Option<Self> {
        let observation_id = json_digest(&json!({
            "budget_chars": entry.budget_chars,
            "history": entry.history,
            "kind": "passive-recall-follow-up",
            "limit": entry.limit,
            "namespace": entry.namespace,
            "query": entry.query,
            "seq": seq,
            "v": 1,
        }))
        .ok()?;
        Some(Self {
            query: entry.query.clone(),
            seq,
            observation_id,
            limit: entry.limit,
            budget_chars: entry.budget_chars,
            history: entry.history,
            demand_decay: entry.demand_decay.clone(),
            demand_context: entry.demand_context.clone(),
        })
    }
}

/// The request a wake or recall actually ranked.
pub(crate) struct QuerySpec {
    pub query: String,
    pub limit: usize,
    pub budget_chars: usize,
    pub history: bool,
    pub demand_decay: String,
    pub demand_context: String,
    pub seqs: Vec<i64>,
}

#[derive(Debug)]
pub(crate) struct RecallTrace {
    entries: Mutex<VecDeque<TracedQuery>>,
}

impl Default for RecallTrace {
    fn default() -> Self {
        Self {
            entries: Mutex::new(VecDeque::with_capacity(TRACE_CAPACITY)),
        }
    }
}

impl RecallTrace {
    pub(crate) fn remember(&self, store: &Store, spec: QuerySpec) {
        if spec.seqs.is_empty() || spec.query.trim().is_empty() {
            return;
        }
        let Ok(state) = events::namespace_state(store.raw_conn(), store.namespace()) else {
            return;
        };
        let observed = TracedQuery {
            namespace: store.namespace().to_owned(),
            query: spec.query,
            limit: spec.limit,
            budget_chars: spec.budget_chars,
            history: spec.history,
            demand_decay: spec.demand_decay,
            demand_context: spec.demand_context,
            seqs: spec.seqs,
            revision: state.revision,
            observed_at: now(),
        };
        let mut entries = self.entries.lock().unwrap_or_else(|err| err.into_inner());
        if let Some(index) = entries
            .iter()
            .position(|entry| entry.same_request(&observed))
        {
            entries.remove(index);
        } else if entries.len() == TRACE_CAPACITY {
            entries.pop_front();
        }
        entries.push_back(observed);
    }

    /// One label per source, taken from the newest matching query in this namespace.
    pub(crate) fn labels_for(&self, namespace: &str, seqs: &[i64]) -> Vec<PassiveLabel> {
        let entries = self.entries.lock().unwrap_or_else(|err| err.into_inner());
        let mut labels: Vec<PassiveLabel> = Vec::new();
        for &seq in seqs {
            let Some(entry) = entries
                .iter()
                .filter(|entry| entry.namespace == namespace && entry.seqs.contains(&seq))
                .max_by(|left, right| {
                    left.observed_at
                        .total_cmp(&right.observed_at)
                        .then(left.revision.cmp(&right.revision))
                })
            else {
                continue;
            };
            let Some(label) = PassiveLabel::from_entry(entry, seq) else {
                continue;
            };
            if labels
                .iter()
                .any(|existing| existing.observation_id == label.observation_id)
            {
                continue;
            }
            labels.push(label);
        }
        labels
    }
}

/// Project recall matches carry `kind`. Attached conversation hits do not.
pub(crate) fn project_match_seqs(matches: &Value) -> Vec<i64> {
    distinct_seqs(matches.as_array(), |item| {
        item.get("kind").and_then(Value::as_str).is_some()
    })
}

/// Leaf sources from `zoom`: one event, or the two leaves of a width-2 interval.
pub(crate) fn leaf_seqs(zoom: &Value) -> Vec<i64> {
    distinct_seqs(zoom.get("items").and_then(Value::as_array), |item| {
        item.get("type").and_then(Value::as_str) == Some("source")
    })
}

pub(crate) fn evidence_seqs(verified: &Value) -> Vec<i64> {
    let Some(items) = verified.get("evidence").and_then(Value::as_array) else {
        return Vec::new();
    };
    let mut seqs = Vec::new();
    for item in items {
        let Some(seq) = item.get("source_seq").and_then(Value::as_i64) else {
            continue;
        };
        if !seqs.contains(&seq) {
            seqs.push(seq);
        }
    }
    seqs
}

fn distinct_seqs(items: Option<&Vec<Value>>, include: impl Fn(&Value) -> bool) -> Vec<i64> {
    let Some(items) = items else {
        return Vec::new();
    };
    let mut seqs = Vec::new();
    for item in items {
        if !include(item) {
            continue;
        }
        let Some(seq) = item.get("seq").and_then(Value::as_i64) else {
            continue;
        };
        if !seqs.contains(&seq) {
            seqs.push(seq);
        }
    }
    seqs
}

/// Record labels when this connection can write. A read-only connection returns
/// the labels unchanged so the caller can try the writer without touching this file.
pub(crate) fn follow_up(store: &mut Store, trace: &RecallTrace, seqs: &[i64]) -> Vec<PassiveLabel> {
    let labels = trace.labels_for(store.namespace(), seqs);
    if labels.is_empty() || store.writable().is_err() {
        return labels;
    }
    store.record_passive_labels(&labels);
    Vec::new()
}

impl Store {
    /// Busy, conflict, stale, and read-only outcomes are ignored. The caller has
    /// already produced the zoom or verify result.
    pub(crate) fn record_passive_labels(&mut self, labels: &[PassiveLabel]) {
        if labels.is_empty() || self.writable().is_err() {
            return;
        }
        for label in labels {
            let _ = self.learn_recall_with_demand(
                &label.query,
                label.seq,
                &label.observation_id,
                label.limit,
                label.budget_chars,
                label.history,
                &label.demand_decay,
                &label.demand_context,
            );
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        domain::{Claim, EventKind},
        service::{Note, Store, StoreConfig, recall::WAKE_RANK_LIMIT},
    };
    use serde_json::json;
    use tempfile::tempdir;

    fn note(text: &str) -> Note {
        Note {
            text: text.into(),
            kind: EventKind::Note,
            key: None,
            source: None,
            tags: vec![],
            pin: false,
            event_time: None,
            idempotency_key: None,
        }
    }

    fn spec(query: &str, seqs: Vec<i64>) -> QuerySpec {
        QuerySpec {
            query: query.into(),
            limit: 4,
            budget_chars: 4000,
            history: false,
            demand_decay: "1".into(),
            demand_context: "unconditional".into(),
            seqs,
        }
    }

    fn feedback_count(store: &Store) -> i64 {
        store
            .raw_conn()
            .query_row(
                "SELECT COUNT(*) FROM recall_feedback_v1 WHERE namespace_id=(SELECT id FROM namespaces WHERE name=?)",
                [store.namespace()],
                |row| row.get(0),
            )
            .unwrap()
    }

    fn backend(store: &Store, query: &str) -> String {
        store.recall(query, 8, 6000, "auto", false).unwrap()["retrieval"]["selection"]["backend"]
            .as_str()
            .unwrap()
            .to_owned()
    }

    fn remember_recall(
        trace: &RecallTrace,
        store: &Store,
        query: &str,
        limit: usize,
        budget: usize,
    ) {
        let value = store.recall(query, limit, budget, "auto", false).unwrap();
        trace.remember(
            store,
            QuerySpec {
                query: query.into(),
                limit,
                budget_chars: budget,
                history: false,
                demand_decay: "1".into(),
                demand_context: "unconditional".into(),
                seqs: project_match_seqs(&value["matches"]),
            },
        );
    }

    #[test]
    fn leaf_and_evidence_seqs_ignore_summaries_and_repeat_a_source_once() {
        let range = json!({
            "lo": 0,
            "hi": 3,
            "leaf": false,
            "items": [
                {"type": "interval", "lo": 0, "hi": 1},
                {"type": "summary", "lo": 2, "hi": 3, "text": "approx"}
            ]
        });
        assert!(leaf_seqs(&range).is_empty());
        let pair = json!({
            "items": [
                {"type": "source", "seq": 2},
                {"type": "source", "seq": 3},
                {"type": "source", "seq": 2}
            ]
        });
        assert_eq!(leaf_seqs(&pair), vec![2, 3]);
        let verified = json!({
            "evidence": [
                {"source_seq": 4},
                {"source_seq": null},
                {"key": "absent"},
                {"source_seq": 4},
                {"source_seq": 9}
            ]
        });
        assert_eq!(evidence_seqs(&verified), vec![4, 9]);
    }

    #[test]
    fn ring_keeps_the_newest_query_for_a_namespace_and_drops_the_oldest() {
        let alpha = Store::open_memory("alpha").unwrap();
        let beta = Store::open_memory("beta").unwrap();
        let trace = RecallTrace::default();
        trace.remember(&alpha, spec("older", vec![0]));
        trace.remember(&alpha, spec("newer", vec![0]));
        let labels = trace.labels_for("alpha", &[0]);
        assert_eq!(labels.len(), 1);
        assert_eq!(labels[0].query, "newer");
        assert!(trace.labels_for("beta", &[0]).is_empty());
        trace.remember(&beta, spec("newer", vec![0]));
        assert_eq!(trace.labels_for("beta", &[0]).len(), 1);
        assert_ne!(
            trace.labels_for("alpha", &[0])[0].observation_id,
            trace.labels_for("beta", &[0])[0].observation_id
        );

        for seq in 0..TRACE_CAPACITY + 1 {
            trace.remember(&alpha, spec(&format!("q{seq}"), vec![seq as i64]));
        }
        assert!(trace.labels_for("alpha", &[0]).is_empty());
        assert_eq!(
            trace.labels_for("alpha", &[TRACE_CAPACITY as i64])[0].query,
            format!("q{TRACE_CAPACITY}")
        );
        assert_eq!(
            trace
                .entries
                .lock()
                .unwrap_or_else(|err| err.into_inner())
                .len(),
            TRACE_CAPACITY
        );
    }

    #[test]
    fn repeated_recall_refreshes_revision_without_growing_the_ring() {
        let mut store = Store::open_memory("n").unwrap();
        store.note(&note("alpha signal")).unwrap();
        let trace = RecallTrace::default();
        remember_recall(&trace, &store, "alpha signal", 4, 4000);
        let first = trace.labels_for("n", &[0])[0].observation_id.clone();
        let revision = trace
            .entries
            .lock()
            .unwrap_or_else(|err| err.into_inner())
            .back()
            .unwrap()
            .revision;
        store.note(&note("later note")).unwrap();
        remember_recall(&trace, &store, "alpha signal", 4, 4000);
        let entries = trace.entries.lock().unwrap_or_else(|err| err.into_inner());
        assert_eq!(entries.len(), 1);
        assert!(entries.back().unwrap().revision > revision);
        assert!(entries.back().unwrap().observed_at.is_finite());
        drop(entries);
        assert_eq!(trace.labels_for("n", &[0])[0].observation_id, first);
    }

    #[test]
    fn recall_then_zoom_or_verify_leaves_cold_start_once_and_ignores_other_sources() {
        let mut store = Store::open_memory("n").unwrap();
        store.note(&note("alpha signal one")).unwrap();
        store.note(&note("beta unrelated")).unwrap();
        store.fact("marker", "alpha signal two", None).unwrap();
        assert_eq!(backend(&store, "alpha signal"), "cold_start");
        let trace = RecallTrace::default();
        remember_recall(&trace, &store, "alpha signal", 8, 6000);
        let matches = project_match_seqs(
            &store
                .recall("alpha signal", 8, 6000, "auto", false)
                .unwrap()["matches"],
        );
        assert!(matches.contains(&0) && matches.contains(&2));
        assert!(!matches.contains(&1));

        let unrelated = store.zoom(1, None).unwrap();
        assert!(follow_up(&mut store, &trace, &leaf_seqs(&unrelated)).is_empty());
        assert_eq!(feedback_count(&store), 0);
        assert_eq!(backend(&store, "alpha signal"), "cold_start");

        store.note(&note("gamma beacon")).unwrap();
        let range = store.zoom(0, Some(3)).unwrap();
        assert!(leaf_seqs(&range).is_empty());
        assert!(follow_up(&mut store, &trace, &leaf_seqs(&range)).is_empty());
        assert_eq!(feedback_count(&store), 0);

        let zoomed = store.zoom(0, None).unwrap();
        assert_eq!(zoomed["leaf"], true);
        assert!(zoomed.get("duplicate").is_none());
        assert!(follow_up(&mut store, &trace, &leaf_seqs(&zoomed)).is_empty());
        assert_eq!(feedback_count(&store), 1);
        assert_eq!(backend(&store, "alpha signal"), "rust");
        let again = store.zoom(0, None).unwrap();
        assert!(follow_up(&mut store, &trace, &leaf_seqs(&again)).is_empty());
        assert_eq!(feedback_count(&store), 1);

        let pair = store.zoom(0, Some(1)).unwrap();
        assert_eq!(leaf_seqs(&pair), vec![0, 1]);
        assert!(follow_up(&mut store, &trace, &leaf_seqs(&pair)).is_empty());
        assert_eq!(feedback_count(&store), 1);

        let verified = store
            .verify(
                &[Claim::Equals {
                    key: "marker".into(),
                    equals: "alpha signal two".into(),
                }],
                8,
                None,
            )
            .unwrap();
        assert_eq!(verified["answer"], true);
        assert!(verified.get("selection").is_none());
        assert_eq!(evidence_seqs(&verified), vec![2]);
        assert!(follow_up(&mut store, &trace, &evidence_seqs(&verified)).is_empty());
        assert_eq!(feedback_count(&store), 2);
        assert_eq!(backend(&store, "alpha signal"), "rust");
    }

    #[test]
    fn wake_query_matches_include_priority_facts_and_record_on_zoom() {
        let mut store = Store::open_memory("n").unwrap();
        store.fact("marker", "alpha signal two", None).unwrap();
        store.note(&note("alpha signal one")).unwrap();
        let wake = store
            .wake_scoped(8000, Some("alpha signal"), None, "1", "unconditional", None)
            .unwrap();
        assert!(wake.query_seqs.contains(&0), "{}", wake.value);
        assert!(wake.query_seqs.contains(&1), "{}", wake.value);
        let fact = &wake.value["items"][0];
        assert_eq!(fact["seq"], 0);
        assert!(fact.get("score").is_none());
        let trace = RecallTrace::default();
        trace.remember(
            &store,
            QuerySpec {
                query: "alpha signal".into(),
                limit: WAKE_RANK_LIMIT,
                budget_chars: 8000,
                history: false,
                demand_decay: "1".into(),
                demand_context: "unconditional".into(),
                seqs: wake.query_seqs,
            },
        );
        let zoomed = store.zoom(0, None).unwrap();
        assert!(follow_up(&mut store, &trace, &leaf_seqs(&zoomed)).is_empty());
        assert_eq!(feedback_count(&store), 1);
        assert_eq!(backend(&store, "alpha signal"), "rust");
    }

    #[test]
    fn read_only_follow_up_returns_labels_and_the_writer_records_them_once() {
        let dir = tempdir().unwrap();
        let db = dir.path().join("db");
        let trace = RecallTrace::default();
        let seq = {
            let mut store = Store::open(StoreConfig::new(&db, "n")).unwrap();
            store.note(&note("alpha signal")).unwrap();
            remember_recall(&trace, &store, "alpha signal", 4, 4000);
            0
        };
        let mut reader = Store::open_read_only(&db, "n").unwrap();
        let zoomed = reader.zoom(seq, None).unwrap();
        assert_eq!(zoomed["leaf"], true);
        let pending = follow_up(&mut reader, &trace, &leaf_seqs(&zoomed));
        assert_eq!(pending.len(), 1);
        assert_eq!(feedback_count(&reader), 0);
        drop(reader);
        let mut writer = Store::open_existing(&db, "n").unwrap();
        writer.record_passive_labels(&pending);
        assert_eq!(feedback_count(&writer), 1);
        writer.record_passive_labels(&pending);
        assert_eq!(feedback_count(&writer), 1);
        assert_eq!(backend(&writer, "alpha signal"), "rust");
    }

    #[test]
    fn a_conflicting_observation_id_does_not_fail_the_follow_up() {
        let mut store = Store::open_memory("n").unwrap();
        store.note(&note("alpha signal")).unwrap();
        let trace = RecallTrace::default();
        remember_recall(&trace, &store, "alpha signal", 4, 4000);
        let labels = trace.labels_for("n", &[0]);
        let label = &labels[0];
        store
            .learn_recall(
                &label.query,
                label.seq,
                &label.observation_id,
                label.limit,
                label.budget_chars + 1,
                label.history,
            )
            .unwrap();
        store.record_passive_labels(&labels);
        assert_eq!(feedback_count(&store), 1);
        assert_eq!(store.zoom(0, None).unwrap()["items"][0]["seq"], 0);
    }
}
