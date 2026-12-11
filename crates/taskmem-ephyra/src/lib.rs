//! Coverage-guided properties for TaskMem, `taskmem-core`, and `taskmem-scalar`.
#![forbid(unsafe_code)]

#[cfg(test)]
mod arena;
#[cfg(test)]
mod core;
#[cfg(test)]
mod digest;
#[cfg(test)]
mod evidence_store;
#[cfg(test)]
mod metric;
#[cfg(test)]
mod scalar;
#[cfg(test)]
mod summary_and_theory;

#[cfg(test)]
fn coverage_for(crate_name: &str) -> ephyra::Config {
    let mut config = ephyra::Config::default();
    config.coverage.filter = crate_name.to_owned();
    config.coverage.guided = cfg!(feature = "coverage");
    config
}

#[cfg(test)]
fn coverage_for_store(crate_name: &str) -> ephyra::Config {
    let mut config = coverage_for(crate_name);
    config.tests = 256;
    config
}
