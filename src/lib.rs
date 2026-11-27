pub mod cli;
pub mod domain;
pub mod features;
pub mod harness;
pub mod math;
pub mod mcp;
pub mod platform;
pub mod service;
pub mod skills;
pub mod storage;

pub const VERSION: &str = env!("CARGO_PKG_VERSION");
