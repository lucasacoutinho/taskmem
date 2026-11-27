use crate::domain::error::{StoreError, StoreResult};
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum RegisterPromotionMode {
    Auto,
    Off,
}

impl RegisterPromotionMode {
    pub fn parse(s: &str) -> StoreResult<Self> {
        match s {
            "auto" => Ok(Self::Auto),
            "off" => Ok(Self::Off),
            _ => Err(StoreError::invalid(format!(
                "register promotion mode must be 'auto' or 'off', got '{s}'"
            ))),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct ModelVersion(pub u64);

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ModelFamily {
    Register,
    Machine,
    SixState,
    OverlapRegister,
    LazyMigration,
}

impl ModelFamily {
    pub fn as_str(&self) -> &'static str {
        match self {
            Self::Register => "register",
            Self::Machine => "machine",
            Self::SixState => "six_state",
            Self::OverlapRegister => "overlap_register",
            Self::LazyMigration => "lazy_migration",
        }
    }

    pub fn parse(s: &str) -> StoreResult<Self> {
        match s {
            "register" => Ok(Self::Register),
            "machine" => Ok(Self::Machine),
            "six_state" => Ok(Self::SixState),
            "overlap_register" => Ok(Self::OverlapRegister),
            "lazy_migration" => Ok(Self::LazyMigration),
            _ => Err(StoreError::invalid(format!("Unknown model family: {s}"))),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum ModelLocation {
    Sqlite,
    ArenaSlot(u64),
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ModelConfig {
    pub family: String,
    pub config: serde_json::Value,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ModelRecord {
    pub namespace: String,
    pub name: String,
    pub family: String,
    pub spec_hash: String,
    pub config: serde_json::Value,
    pub bits: u32,
    pub payload: Vec<u8>,
    pub version: u64,
    pub last_request: Option<String>,
    pub slot_index: Option<u64>,
}
