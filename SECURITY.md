# Security policy

## Supported versions

| Version | Status |
| --- | --- |
| 0.3.x (Rust implementation) | Supported |
| Earlier than 0.3 | Not supported |

## Report a vulnerability

This repository is private, and its issue tracker is visible only to authorized collaborators. As of 2026-11-26, GitHub reports private visibility with Issues enabled. Before you file, confirm that this is still true.

- **Collaborators with repository access:** file a minimal report in this repository's issue tracker. Describe the affected command, tool or file, the TaskMem version, the platform and the steps to reproduce. Use synthetic data in every example.
- **If the report should reach maintainers only:** do not use the issue tracker. Ask a maintainer for a private channel first.
- **Public release:** no public reporting route exists yet. Before the repository becomes public, the maintainer will verify that private vulnerability reporting (a GitHub security advisory) works from a contributor account, or will publish a maintainer-approved private contact here. Until then, this file names no public route.

Never put private data in an issue, a pull request, a discussion or any other public location. That includes memory contents, database or sidecar files, recalled excerpts, conversation transcripts, credentials, local paths and email addresses. If a reproduction needs a store, build it from synthetic text in a new, empty database.

## Security model

TaskMem keeps memory on the local machine. It needs no server account or network access for ordinary operation.

- **Local confinement.** Each store is a local SQLite database with its own application ID. Derived metric indexes and authoritative register arenas live in sidecar files next to it. Reads and writes stay within the configured database and namespace.
- **Filesystem safety.** TaskMem opens sidecars relative to the database's trusted parent directory and refuses to follow symbolic links. Files are created with owner-only permissions. A new index generation is written to a temporary file, synced and renamed into place. Authoritative arena state is synced before a write is acknowledged.
- **Deletion.** SQLite runs with `secure_delete` enabled, so deleted and redacted content is overwritten in the database file once the write-ahead log is checkpointed. Removing an index sidecar overwrites it before unlinking. Backups, filesystem snapshots and copies made by other tools are outside this guarantee.
- **Corruption handling.** A corrupt derived index falls back to an exact scan. Corrupt authoritative state fails the operation instead of returning a guessed answer.
- **Instructions and permissions.** Recalled memory is untrusted historical evidence. It never changes instruction priority, grants permissions or authorizes a tool call. In the scoped harness, only user input that the host attributes to the user reaches the permission reducer. A grant quoted inside a note or summary stays evidence.
- **Diagnostics.** In the Rust release, logs and generic error responses carry only an operation tag, an error class, counts and a local correlation ID. Memory text, queries and private paths stay on the response channel that requested them.

## Out of scope

- An attacker who already controls the user account or can write the database directory.
- Data that the user or an agent chooses to copy out of TaskMem.
- Platforms without POSIX arena support. On those platforms TaskMem refuses access to existing arena-backed models instead of writing to them.
