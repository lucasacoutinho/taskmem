use serde_json::json;
use taskmem::domain::StoreError;

const PREFIX: &str = "TASKMEM_ERR:";

pub(crate) fn encode_store_error(err: StoreError) -> napi::Error {
    let payload = json!({
        "class": err.class.category(),
        "cli_type": err.cli_type,
        "message": err.message,
        "unknown_outcome": err.unknown_outcome,
        "detail": err.detail.map(|d| *d),
    });
    napi::Error::from_reason(format!("{PREFIX}{payload}"))
}

pub(crate) fn closed_error() -> napi::Error {
    let payload = json!({
        "class": "closed",
        "cli_type": "ClosedStoreError",
        "message": "TaskMem store is closed",
        "unknown_outcome": false,
        "detail": null,
    });
    napi::Error::from_reason(format!("{PREFIX}{payload}"))
}

pub(crate) fn invalid_error(message: impl Into<String>) -> napi::Error {
    encode_store_error(StoreError::invalid(message))
}

pub(crate) fn internal_error(message: impl Into<String>) -> napi::Error {
    encode_store_error(StoreError::internal(message))
}
