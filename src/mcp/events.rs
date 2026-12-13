//! The `io.modelcontextprotocol/events` extension (SEP-3415) over the namespace change cursor.
//!
//! Two event types replay admitted sources: `taskmem.fact.admitted` and `taskmem.note.admitted`.
//! A cursor is the decimal sequence number of the last delivered source. Occurrences carry
//! pointers only; read the stored text with `zoom` or `lookup`.
use crate::{
    domain::{StoreError, StoreResult},
    service::Store,
    storage::coordination::{ChangeQuery, FACT_EVENT, MAX_CHANGES, NOTE_EVENT},
};
use rmcp::{
    ErrorData,
    model::{ErrorCode, JsonObject},
};
use serde::Deserialize;
use serde_json::{Value, json};

pub(super) const EXTENSION: &str = "io.modelcontextprotocol/events";
pub(super) const SUBSCRIPTION_ID: &str = "io.modelcontextprotocol/subscriptionId";
/// Suggested delay before the next poll when nothing is pending.
pub(super) const NEXT_POLL_MS: u64 = 2_000;
pub(super) const DEFAULT_HEARTBEAT_MS: u64 = 30_000;
const HEARTBEAT_MS: std::ops::RangeInclusive<u64> = 250..=60_000;
const DEFAULT_MAX_EVENTS: usize = 32;
const MAX_KEYS: usize = 64;
const RESOURCE_EXHAUSTED: i32 = -32025;
const UNSUPPORTED: i32 = -32026;
const NOT_FOUND: i32 = -32023;
/// Admissible kinds other than `fact`. A redacted source no longer matches either event type.
const NOTE_KINDS: [&str; 5] = ["note", "decision", "observation", "error", "procedure"];

/// Settings advertised under `capabilities.extensions`. rmcp 3.5.1 cannot send custom
/// notifications on a `subscriptions/listen` stream, so the list never changes.
pub(super) fn settings() -> JsonObject {
    let Value::Object(settings) = json!({"listChanged": false}) else {
        unreachable!()
    };
    settings
}

fn payload_schema() -> Value {
    json!({
        "type": "object",
        "properties": {
            "id": {"type": "integer"},
            "seq": {"type": "integer"},
            "kind": {"type": "string"},
            "key": {"type": ["string", "null"]},
            "active": {"type": "boolean"}
        },
        "required": ["id", "seq", "kind", "key", "active"],
        "additionalProperties": false
    })
}

pub(super) fn list() -> Value {
    json!({
        "resultType": "complete",
        "events": [
            {
                "name": FACT_EVENT,
                "title": "Fact admitted",
                "description": "A keyed fact was admitted. Data carries pointers only; read the value with lookup.",
                "delivery": ["poll", "push"],
                "inputSchema": {
                    "type": "object",
                    "properties": {
                        "keys": {"type": "array", "items": {"type": "string"}, "maxItems": MAX_KEYS}
                    },
                    "additionalProperties": false
                },
                "payloadSchema": payload_schema()
            },
            {
                "name": NOTE_EVENT,
                "title": "Note admitted",
                "description": "A note was admitted. Data carries pointers only; read the source with zoom.",
                "delivery": ["poll", "push"],
                "inputSchema": {
                    "type": "object",
                    "properties": {
                        "kinds": {"type": "array", "items": {"enum": NOTE_KINDS}}
                    },
                    "additionalProperties": false
                },
                "payloadSchema": payload_schema()
            }
        ]
    })
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct Params {
    name: String,
    #[serde(default)]
    arguments: Option<Value>,
    #[serde(default)]
    cursor: Option<String>,
    #[serde(default)]
    max_age_ms: Option<Value>,
    #[serde(default)]
    max_events: Option<u64>,
    #[serde(default)]
    heartbeat_ms: Option<u64>,
    #[serde(default, rename = "_meta")]
    _meta: Option<Value>,
}

#[derive(Deserialize, Default)]
#[serde(deny_unknown_fields)]
struct Arguments {
    #[serde(default)]
    keys: Vec<String>,
    #[serde(default)]
    kinds: Vec<String>,
}

/// One validated poll or stream request.
pub(super) struct Subscription {
    kinds: Vec<String>,
    keys: Vec<String>,
    /// The last delivered sequence number, or `None` to start from the current head.
    pub cursor: Option<i64>,
    pub max_events: usize,
    pub heartbeat_ms: u64,
}

fn invalid(message: impl Into<String>) -> ErrorData {
    ErrorData::invalid_params(message.into(), None)
}

pub(super) fn exhausted(max: usize) -> ErrorData {
    ErrorData::new(
        ErrorCode(RESOURCE_EXHAUSTED),
        "too many event streams",
        Some(json!({"limit": "streams", "max": max})),
    )
}

pub(super) fn parse(params: Option<Value>) -> Result<Subscription, ErrorData> {
    let params: Params = serde_json::from_value(params.unwrap_or_else(|| json!({})))
        .map_err(|e| invalid(format!("invalid events params: {e}")))?;
    let name = match params.name.as_str() {
        FACT_EVENT => FACT_EVENT,
        NOTE_EVENT => NOTE_EVENT,
        _ => {
            return Err(ErrorData::new(
                ErrorCode(NOT_FOUND),
                "unknown event type",
                Some(json!({"kind": "event"})),
            ));
        }
    };
    if params.max_age_ms.is_some_and(|v| !v.is_null()) {
        return Err(ErrorData::new(
            ErrorCode(UNSUPPORTED),
            "maxAgeMs is not supported; replay follows the sequence cursor",
            Some(json!({"feature": "maxAgeMs"})),
        ));
    }
    let arguments: Arguments = match params.arguments {
        None | Some(Value::Null) => Arguments::default(),
        Some(value) => serde_json::from_value(value)
            .map_err(|e| invalid(format!("invalid event arguments: {e}")))?,
    };
    let (kinds, keys) = if name == FACT_EVENT {
        if !arguments.kinds.is_empty() {
            return Err(invalid("kinds applies only to note events"));
        }
        if arguments.keys.len() > MAX_KEYS {
            return Err(invalid(format!("keys accepts at most {MAX_KEYS} entries")));
        }
        for key in &arguments.keys {
            crate::domain::evidence::validate_key(key).map_err(|e| invalid(e.to_string()))?;
        }
        (vec!["fact".to_owned()], arguments.keys)
    } else {
        if !arguments.keys.is_empty() {
            return Err(invalid("keys applies only to fact events"));
        }
        let mut kinds = Vec::new();
        for kind in arguments.kinds {
            if !NOTE_KINDS.contains(&kind.as_str()) {
                return Err(invalid("kinds must name note kinds other than fact"));
            }
            if !kinds.contains(&kind) {
                kinds.push(kind);
            }
        }
        if kinds.is_empty() {
            kinds = NOTE_KINDS.map(str::to_owned).to_vec();
        }
        (kinds, Vec::new())
    };
    let cursor = params
        .cursor
        .map(|c| {
            c.parse::<i64>()
                .ok()
                .filter(|seq| *seq >= -1)
                .ok_or_else(|| invalid("cursor must come from an earlier events response"))
        })
        .transpose()?;
    let max_events = match params.max_events {
        None => DEFAULT_MAX_EVENTS,
        Some(n) => usize::try_from(n)
            .ok()
            .filter(|n| (1..=MAX_CHANGES).contains(n))
            .ok_or_else(|| invalid(format!("maxEvents must be from 1 to {MAX_CHANGES}")))?,
    };
    let heartbeat_ms = params
        .heartbeat_ms
        .unwrap_or(DEFAULT_HEARTBEAT_MS)
        .clamp(*HEARTBEAT_MS.start(), *HEARTBEAT_MS.end());
    Ok(Subscription {
        kinds,
        keys,
        cursor,
        max_events,
        heartbeat_ms,
    })
}

/// One page of occurrences after `after`, or the current head when `after` is `None`.
pub(super) struct Page {
    pub events: Vec<Value>,
    pub cursor: i64,
    pub truncated: bool,
    pub has_more: bool,
}

pub(super) fn read(store: &mut Store, sub: &Subscription, after: Option<i64>) -> StoreResult<Page> {
    let Some(after) = after else {
        let head = store.changes(
            &ChangeQuery {
                since_seq: -1,
                kinds: Vec::new(),
                keys: Vec::new(),
                limit: 1,
            },
            true,
        )?;
        return Ok(Page {
            events: Vec::new(),
            cursor: head["head_seq"]
                .as_i64()
                .ok_or_else(|| StoreError::internal("head"))?,
            truncated: false,
            has_more: false,
        });
    };
    let page = store.changes(
        &ChangeQuery {
            since_seq: after,
            kinds: sub.kinds.clone(),
            keys: sub.keys.clone(),
            limit: sub.max_events,
        },
        true,
    )?;
    let events = page["changes"]
        .as_array()
        .into_iter()
        .flatten()
        .map(|c| {
            json!({
                "eventId": c["event_id"],
                "name": c["name"],
                "timestamp": c["timestamp"],
                "data": c["data"],
                "cursor": c["cursor"],
            })
        })
        .collect();
    Ok(Page {
        events,
        cursor: page["next_since_seq"]
            .as_i64()
            .ok_or_else(|| StoreError::internal("cursor"))?,
        truncated: page["truncated"].as_bool() == Some(true),
        has_more: page["has_more"].as_bool() == Some(true),
    })
}

/// The `events/poll` result. Poll occurrences carry the cursor at the response level only.
pub(super) fn poll_result(mut page: Page) -> Value {
    for event in &mut page.events {
        event.as_object_mut().map(|e| e.remove("cursor"));
    }
    json!({
        "resultType": "complete",
        "events": page.events,
        "cursor": page.cursor.to_string(),
        "truncated": page.truncated,
        "hasMore": page.has_more,
        "nextPollMs": if page.has_more { 0 } else { NEXT_POLL_MS },
    })
}
