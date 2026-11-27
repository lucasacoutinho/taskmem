//! The host harness: lcode attachments, host hook events, hook installation and the scoped
//! profile. `taskmem-harness` routes its arguments through [`run::main_entry`].

pub mod attached;
pub mod hooks;
pub mod install;
pub mod json;
pub mod profile;
pub mod run;

pub use run::main_entry;
