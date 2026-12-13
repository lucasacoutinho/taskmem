#![forbid(unsafe_code)]

mod arena_lifecycle;
mod backup_archive_lifecycle;
mod coordination_lifecycle;
mod evidence_lifecycle;
mod lifecycle;
mod metric_index_lifecycle;
mod profile_lifecycle;
mod summary_lifecycle;
mod wake_demand_lifecycle;

fn main() -> std::io::Result<()> {
    tear_host::serve_tests(vec![
        lifecycle::test::<evidence_lifecycle::EvidenceLifecycle>(),
        lifecycle::test::<summary_lifecycle::SummaryLifecycle>(),
        lifecycle::test::<arena_lifecycle::ArenaLifecycle>(),
        lifecycle::test::<metric_index_lifecycle::MetricIndexLifecycle>(),
        lifecycle::test::<backup_archive_lifecycle::BackupArchiveLifecycle>(),
        lifecycle::test::<profile_lifecycle::ProfileLifecycle>(),
        lifecycle::test::<wake_demand_lifecycle::WakeDemandLifecycle>(),
        lifecycle::test::<coordination_lifecycle::CoordinationLifecycle>(),
    ])
}
