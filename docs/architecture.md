# TaskMem 2.0.0 architecture

TaskMem stores evidence locally. SQLite holds source events, keyed history, summaries and model metadata. Some finite models also need a register arena for recovery. Metric indexes can be rebuilt from source data. Section 7 describes a possible distributed backend.

## 1. Evidence and revisions

Each namespace has an ordered sequence of source events. A keyed fact replaces the active value and preserves the previous admission. `lookup` and `verify` pin a revision and read every key from one snapshot. A probe can establish absence. When the allowance runs out, uninspected keys are unresolved. Revising or redacting a fact in place expires pins whose prefix included the edit. [Keyed evidence contract](api.md#revision-consistent-keyed-evidence)

## 2. Executables and library

| Component | Responsibility |
| --- | --- |
| `taskmem`, `src/cli/`, `src/cli.rs` | Parse commands and global options, run the store or finite theory operations, and start MCP on stdio. |
| `src/mcp/` | Negotiate and dispatch requests with the Rust MCP SDK. Keep store connections available across requests and record read counters outside the response path. |
| `taskmem-harness`, `src/harness/` | Resolve a checkout, scope a repository profile, process host hooks and read attached lcode conversations. |
| `src/service/` | Admit writes, pin read snapshots, rank sources, validate summary merges, advance models and coordinate backups. Rust callers use `taskmem::service::{Store, StoreConfig}`. |
| `src/storage/`, `src/platform/` | Migrate SQLite, query evidence and model state, operate register slots and metric generations, and implement filesystem locking and publication. |
| `src/features/`, `src/math/` | Tokenize and encode sources, compute distances and run the finite theory families. `taskmem::math::theory::run` accepts a family, an operation and JSON arguments. |
| `src/skills.rs`, `assets/skills/taskmem/` | Install bundled instructions, track owned files and check for local edits. |
| `crates/taskmem-scalar/`, `proofs/anneal/` | `#![no_std]` zero-dependency scalar kernels verified at the Rust MIR level via Google Anneal. |
| `crates/taskmem-core/` | Verus-verified evidence, dyadic, arena, profile, demand, shift-register, and folded clockless register algorithms. |
| `crates/taskmem-ephyra/`, `crates/taskmem-tear-host/` | Coverage-guided property tests (Ephyra) and deterministic stateful lifecycle simulations (Tear). |
| `manuscript/paper/` | Accompanying mathematical paper PDF and LaTeX source. |

Both binaries link the Rust library. The default MCP catalog contains eight tools for everyday evidence reads and writes. `taskmem mcp --tools full` also exposes summary maintenance, source feedback, theory and model operations. Adding `,coordination` exposes conditional facts, the change cursor, fenced leases and the MCP events extension. The CLI places global scope options before the subcommand. [CLI and MCP contracts](api.md)

## 3. Schema v5 and write identity

Schema v5 assigns each namespace an integer ID and uses it in related tables and indexes. FTS5 indexes event text using the event table as external content. A source admission and its key, retry binding and searchable text commit together. Replaying the same idempotency key and request returns the original receipt. Changing the request under that key is a conflict.

The store derives ordinary feature vectors from source text and the encoder fingerprint. Consolidation writes vectors into an immutable `.tmidx` generation. Migration preserves exceptional legacy vectors when recomputation would change their bits. A writable upgrade migrates historical v0 through v4 stores. The backup command can capture their original schema before the first upgrade.

Schema v6 adds one table, `coordination_leases`, keyed by namespace and scope. It holds ephemeral leases with a fencing epoch, holder, grant and expiry times, and optional metadata. The store creates it lazily on the first lease write, so stores that never use leases stay at v5. Leases are not evidence: FTS5, `wake`, summaries and archive export never read this table. Releasing a lease clears its holder and keeps the epoch, so a later grant always has a larger epoch. The pure precondition and lease transitions live in `crates/taskmem-core/src/coordination.rs` and are verified with Verus. Conditional facts check their precondition in the admission transaction after an idempotent replay and before keyed deduplication. [Live coordination](api.md#live-coordination)

## 4. Reading under a budget

`wake` gives priority to pins and current facts, adds query matches and feedback-selected sources, then fills remaining space from recent history and available dyadic summaries. It streams the history frontier into the remaining character budget. A source excerpt keeps its citation and truncation information. Use `zoom` for a full original event. The budget limits returned text, while ranking a query can require additional database work.

`recall` offers lexical, BM25, hybrid and exact metric ranking. For metric queries the store validates a published generation's identity, digest, encoder and geometry before trusting its pruning bounds. A bounded process-local cache reuses that validation while the file still identifies the same generation. Invalid or stale indexes fall back to exhaustive ranking. Equal distances use source ID as the tie break. Consolidation checks the source revision before publishing and collects unreferenced metric generations. [Metric and revision contracts](revisions.md)

## 5. Model persistence and recovery

Temporal models keep exact rational state in SQLite. Register and machine models may place a small fixed-width state in a `.tmreg` slot on a supported filesystem. Each slot has two checksummed halves and a generation. The writer protects the current half, publishes a successor, and records enough identity to recognize a retry. A SQLite-only backup of an arena-backed model can miss its authoritative payload. Use `taskmem backup` to capture a consistent SQLite image and its referenced arenas. `restore` verifies the manifest and publishes into a new directory. [Model operations](operations.md)

## 6. Deployment and lifecycle

Install both executables with `cargo install --locked --path .`. Configure a database and namespace explicitly when an agent host shares the store across sessions. A namespace scopes evidence inside the file. Filesystem access controls who can read or modify it. Harness hooks honor `TASKMEM_DB`; temporary evaluation checkouts need an explicit database or opt-in to capture into the home store.

Use `Store::export_archive` to write a checksummed gzip archive of the source tables and authoritative arenas. `Store::import_archive` restores it into an empty store. Rebuild metric indexes after import. The CLI exposes these operations under `archive`. `namespace purge` removes namespace rows and their FTS entries in one transaction, then collects unreferenced metric generations. An authoritative register arena blocks the purge. Use the backup procedure above to preserve its model state. [Installation and platform support](../README.md)

## 7. Future distributed-storage design

A memory space should outlive the machine that stores its hot copy. The design target is a storage service that many bots, applications and devices can use independently. One logical history belongs to a **space**. Serving nodes can move, disappear, or be added without changing the space ID, rewriting citations, or assigning a permanent VM to every user.

TaskMem 2.0.0 commits through its local Rust store. The following design would move the point of commitment to shared storage and allow another host to recover the same history. It requires a publication protocol, authenticated clients and qualification on the storage provider.

### Three systems and the design choice

| Reference | Mechanism worth carrying into TaskMem |
| --- | --- |
| Cursor Continuity | Receive a batch, persist the immutable data, then conditionally publish the pointer that makes it visible. Fast local disks serve reads. Placement is a performance choice because another node can reconstruct the data. The cost of a network round trip per dependent graph edge makes bulk storage layout important. [Git at any scale](https://cursor.com/blog/git-at-any-scale) |
| Deno celld | A named cell can wake on a fleet node and later leave it. Conditional ownership records and fencing epochs protect takeover. Acknowledging a peer-persisted log before bucket upload requires takeover to recover that outstanding log. [Architecture](https://github.com/denoland/celld) · [Durability and takeover protocol](https://github.com/denoland/celld/blob/main/docs/guarantees.md) |
| Litestream | Organize recovery around snapshots and a contiguous sequence of changes. Verify coverage through the requested restore point. Compaction trades retained restore granularity for less storage and replay. Its background SQLite replication is asynchronous. [How replication and restore work](https://litestream.io/how-it-works/) |

**Decision.** Start the distributed backend with a durable object store, one conditionally updated head per space, and disposable local read models. Make successful head publication the acknowledgement boundary. This pays object-store latency on writes and leaves a small, testable failover protocol. A peer-acknowledged fast path would introduce another place an acknowledged write could exist; it needs a recovery protocol and failure-domain evidence of its own. Plain SQLite WAL replication is insufficient here because an arena-backed model can advance without writing its payload to SQLite.

### Placement, objects and ownership

```mermaid
flowchart LR
    C["SDK, bot or device"] --> R["Authenticate and route by space ID"]
    R --> W["Preferred publisher"]
    R --> F["Read replica"]
    W -->|"upload immutable objects"| O["Segments, checkpoints, source packs"]
    W -->|"conditional replace"| H["Head for one space"]
    F -->|"read current head"| H
    O -->|"verified checkpoint and suffix"| F
    F --> L["Local facts, model state and recall index"]
```

A **space** is the unit of authorization, ordering, replication and retention. A person can own a private space, a team can own a project space, and an application can own a third. A **view** queries an explicitly authorized selection of spaces. It can permit reading three team citations while forbidding a device from retaining a team replica. The first hosted design has no cross-space write transaction.

| Record | Contents and owner |
| --- | --- |
| Space head | At a stable object key, keep the space ID, lineage, writer epoch and holder, policy revision, last committed position, and the digest of an immutable manifest. Every update uses the previous object-store generation as its compare-and-swap precondition. Generation tokens must resist reuse, including after restore. |
| Manifest and journal segment | The manifest identifies the checkpoint and ordered suffix by digest and position range. A binary segment contains one or more admitted operations, their stable source IDs, exact fact and edit effects, operation receipts, normalized times, and affected model definitions or resulting payload/version/retry state. A model-only update advances the commit position even if the public evidence revision stays unchanged. |
| Source packs and checkpoint | Group source bytes in independently readable blocks. Address immutable objects within the tenant, and map stable citation IDs and versions to block offsets. A verified checkpoint carries exact-key state, evidence pin invalidations, model state, retry bindings and source-directory coverage through one committed position. |
| Serving node | Keep the working facts, source directory and optional search index on local SSD. Each materialization records its space, lineage, position, encoder and schema version. A node can drop the entire copy and rebuild it from the published objects. |

The bucket must supply durable object writes, strong reads, atomic conditional create/replace for a single key, and correct ranged reads. Qualify the intended provider and region against those operations. Routing can use rendezvous hashing over healthy nodes to prefer the warm publisher. A takeover conditionally changes the epoch and holder on the **same head** that gates commits. A delayed process can upload an orphan object, but a write using its old head generation cannot commit. A directory listing, expired wall-clock timer or peer notification never establishes ownership or the latest revision.

The first provider to qualify is Amazon S3. The proposed hosted adapter uses the AWS SDK for Rust (`aws-sdk-s3`, `aws-config`) and a Tokio runtime in the serving process. An embedded installation needs none of those dependencies. Create a head with `If-None-Match: *`; update with `If-Match` using the ETag returned by a strong GET. Treat the ETag only as a conditional-write token. Keep a strictly increasing publication generation in the head body, including for takeover and compaction. Preserve the head object throughout the life of the space and enforce conditional writes on its key. This prevents returning to an earlier head body when a writer leaves and comes back. A precondition failure requires rereading the head. A timeout after sending the conditional request requires looking up its operation receipt before retrying. [S3 conditional writes](https://docs.aws.amazon.com/AmazonS3/latest/userguide/conditional-writes.html)

### One write, including the lost reply

1. The SDK submits a typed operation with `space_id`, operation ID and optional expected key/source version. The publisher authenticates the caller, reads the head and validates access, preconditions and retry identity at that head. For a small batch, evaluate requests in order against earlier effects in that batch. A new explicit operation ID gets its own binding even if the fact contents match a previous write.
2. The service prepares a versioned binary batch against a private working state. Upload and verify the referenced source packs, journal segment and manifest. The currently published head still denotes the old state. Readers cannot see the staged mutation. The wire instruction and the persisted effect have different jobs: replay applies assigned IDs, values and results directly.
3. Replace the head conditionally. This operation publishes the source, claim, receipt and model effect together. A losing publisher must read the winner’s head, recheck authorization and expectations, and resolve the operation ID before resubmission. Send a success receipt with space, lineage, committed position, evidence revision where applicable, and source ID only after the head change is known to have succeeded.
4. If the publisher dies after publication but before sending the reply, another node recovers the receipt from the published history. The same operation ID and fingerprint returns the original receipt. A changed fingerprint conflicts. After redaction the hosted service returns a retired outcome for that operation ID. Local clients retain their documented conflicting-retry error. Retain only the minimum opaque binding needed to prevent that operation from being admitted again. Remove content-derived fingerprints and source bytes from managed histories on the same purge schedule. A retry cannot recreate the source or reveal whether a proposed plaintext matches it. If the store cannot resolve an uncertain commit, leave the request pending. Old retries outside the declared receipt-retention window require reconciliation.
5. Serve the new revision only from a complete local materialization. In the initial remote design, keep authoritative fact effects, exact source pointers, finite-model payloads, receipts and the applied cursor in one local SQLite transaction. Segment replay uses that transaction to advance the cursor exactly once. A worker crash before apply costs replay time. The remote commit still stands. A derived metric index may be rebuilt or bypassed by an exact scan.

For example, a phone changes a project’s build command. The notation below shows logical fields of the proposed TaskMem binary format. The encoder version and compatibility fixtures will specify its byte layout.

```text
command    PutFact(space=project, op=P7, key=build, expected_source=18, value="cargo build")
effect     FactReplaced(key=build, prior_source=18, source=27, version=1, value_ref=pack3:block8)
receipt    Committed(op=P7, fingerprint=F, lineage=L, position=42, source=27)
citation   (project, L, source=27, version=1, span=[0,11))
```

The new source and receipt share one commit. If the serving node disappears, a desktop can request position 42 from another node and expand the citation to the same eleven bytes. Repacking may change the block location. A source correction or access change still follows the source-version and authorization rules.

The Rust boundary has three owners. The service admits a typed request against a pinned view and supplies explicit IDs and timestamps. The publication backend orders and commits the effects. The journal decoder and applier verify committed effects and materialize them. The hosted adapter needs immutable puts, strong head reads, conditional head replacement and ranged object reads. These storage capabilities belong below the service. Cloud SDK dependencies belong to a separately qualified adapter. Local publication can still use the current SQLite and arena rules. The remote publisher cannot acknowledge a local `Store::note` commit and subsequently try to ship it. A qualification test would apply the same effects to two independent stores. Two stores with different clocks and allocator positions apply the same committed changes without contacting a provider. They must reproduce source 27, its assigned timestamps, its citation bytes, the edit that invalidates a pin, and the model-only change at position 43. The release comparison includes complete operation receipts.

### One read, one cold start, many spaces

A warm exact lookup reads the authoritative head, checks current access and serves a local indexed lookup at that position. A replica behind the requested position catches up or returns unavailable. A cached read may return an explicitly labeled older data position only after checking current access and deletion policy. A disconnected device can serve only the material its export policy permits it to retain. Ranked recall records its coverage and resolves winning citations through the local source directory, grouping range reads by pack. A hash per note is convenient for identity but expensive if following ten citations incurs ten serial remote requests.

A node waking a cold space reads the head, obtains its manifest and verifies the checkpoint. It applies each contiguous segment through the target position, checking lineage, version, digest and request receipts. A missing segment or model payload prevents it from claiming a complete answer. A normal writer handoff keeps the lineage. An administrative restore that intentionally drops later history creates a **new lineage** and reconciles outstanding operations. Access revocations and redactions must be reapplied from current authority before serving any restored bytes.

A query across personal and team spaces returns a vector such as `personal@41, team@96`, stable source citations, and per-space coverage. These revisions may describe different instants. An unavailable space makes the answer partial. In particular, the bot cannot conclude “no team rule” merely because its personal replica has none. Offline clients can commit to a device-owned space or queue proposals to a remotely owned one. Upon reconnect, the remote authority rechecks membership, the operation ID and any expected versions. A namespace string or a cached permission cannot authorize a new read or write.

### Where this scales, and where it stops

Millions of idle spaces need durable objects and no resident process. Independent hot spaces can publish concurrently on different nodes. Additional read replicas can serve one hot space. A single heavily written space still serializes publication at one head. Batching buys throughput at the cost of wait time. If that head remains the bottleneck, split on a real consistency boundary such as independent projects. Keep a fact, its retry identities and its corrections together. Checkpoint the active tail to cap cold replay. Compaction publishes a new manifest by comparing and replacing the same head, even when its logical position stays fixed. Preserve stable source/version mappings, pins and receipt bindings for their retention periods. Collect staged and superseded objects only after accounting for live uploads, retained manifests, readers and the deletion policy. Authorization changes and deletion fences must participate in head ordering. Cached material and old checkpoints cannot bypass current policy. Managed replicas must catch up or discard their cache on reauthorization. Copies already exported to an offline device have a separate retention contract.

**Who sees plaintext and when redacted bytes leave storage.** A hosted TaskMem service operator is trusted with source text, indexes and backups. A client can encrypt its own transport, but the query service reads plaintext to search and expand citations. At the redaction commit, stop serving the affected versions, invalidate search results and cached reads, and fence out publishers with earlier policy. Record a deletion obligation referencing opaque source IDs and the committed position. An older restore must obtain the current deletion obligations before serving traffic.

For managed storage, choose repacking with a **30-day deletion deadline measured from the redaction commit**. Rewrite every retained pack, journal segment and checkpoint that contains the deleted content or a recoverable derived copy. Publish replacement manifests and preserve the tombstone and unaffected sources. When superseding historical recovery points, record their reduced coverage. Remove old object versions, replicated copies, backup generations, indexes, staged uploads and cache copies. Inventory all managed storage locations, including versioned buckets; a head change or delete marker cannot certify removal of older versions. Limit reader leases and backup retention to fit this window. A managed node returning after its lease expires must discard its old cache before serving. A deadline miss stays visible as an overdue deletion. Expired leases alone cannot certify deletion of residual media. Report completion only after all managed copies are accounted for. Independently exported client data is outside this managed deadline. An operator-held local backup taken before redaction still contains that source. Restoring it can reintroduce the text, so an operator handling erasure must purge or replace those copies and reconcile intervening deletions before reopening. The service can attest deletion through its providers’ interfaces; raw provider media sanitization has its own assurance boundary.

The hosted qualification uses a unique source in a segment, pack, checkpoint, replica and backup. After redaction, verify immediate denial on warm, cold and restored readers. After the purge deadline, enumerate prior object versions and backups and verify that neither the source nor its recoverable projections remain. Include an offline replica and an unreachable backup target; each must keep physical purge pending until its storage is verifiably removed or rewritten.

One earlier single-host prototype measured the cold-read cost on 64 one-event batches. Full replay used 65 object GETs. A checkpoint at position 56 plus eight tail records used 10. Both recovered the same state and citation hashes at position 64. The loopback harness injected an 8 ms delay per request. The receipt is `hosted-publication-results.json`, SHA-256 `68b9d16599314e1370cbd196a9ab267bffca9e6ec7a26fb5da0d0639ee72e336`. The harness is `hosted_publication.py`, SHA-256 `d01f1283f3e2a1c92fe42d051bc35df7b007e352ee05fcb04df5f3cc4c5aaac0`. The harness imports the sibling file `binary_lifecycle.py`, SHA-256 `66cc77235b46f5041cbf93170cd3d7af00df991b9491e3950e5305558bbc20b4`. All three are retained locally under `.local/benchmarks/hosted-publication/<receipt-sha256>/`. To rerun on Linux, copy both Python files to a temporary directory and run the harness without arguments. It emits a new receipt on stdout. This comparison motivates bounded replay and provides a fixture for the real backend. It gives no cloud latency or durability measurement.

**What would qualify the backend.** Kill the publisher before and after head publication, resume a displaced publisher after takeover, and race an edit against revocation. Verify one acknowledged history and the right receipt after retry. Delete every serving-node disk and restore from the bucket alone, including a model-only advance with unchanged event export. Check old citations after compaction and prevent redacted sources resurfacing after restore. A test with one unreachable space must yield partial coverage. Run these on the actual storage provider across independent hosts. Measure p95 and p99 acknowledgement latency, reads and bytes per citation, time to wake a cold space, cost per idle space and contention for one hot space. A regional outage is covered only to the extent that the chosen bucket's acknowledged writes survive it.

The first distributed milestone is two independent Rust processes publishing to one real bucket and a third process recovering exact facts, model state and receipts after both local disks are discarded.
