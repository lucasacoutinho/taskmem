# Design of the TaskMem Rust runtime

**Proposal for review** · 26 November 2026 · Maintained by the TaskMem integration maintainer

TaskMem is an embedded database for evidence an agent chooses to keep. The Rust design has two entry points for people and agent hosts, one library that executes requests, and three storage formats. SQLite owns the event history. A register file can own the current state of a finite model. A search index can always be rebuilt from the database. That distinction determines how each operation locks, commits and recovers.

**Status.** The Rust runtime in `src/` implements the CLI, `rmcp` stdio server, host harness, SQLite v0–v4 storage, register arenas, metric indexes, and all 12 scientific theory families. Section 2 names the modules and third-party crates. Section 3 follows one fact across a lost acknowledgement and a later edit. Sections 4–6 cover recovery, measured performance and cutover. Section 7 describes the distributed storage design.

## 1. What the store promises

An agent decides what to record. TaskMem keeps that evidence on the local machine across sessions. The unit of isolation for evidence is a **namespace**. Within it, admitting an event gives it a sequence number. A fact also has a key. Admitting another fact with that key makes the second event current and retains the first as evidence. A caller can pin a lookup to the namespace revision at which it made a decision. Reading another namespace, revising a source in place and running out of reads each have different consequences.

| Operation | Question it answers | Result the caller can rely on |
| --- | --- | --- |
| `wake`, `recall` | What might help with this task, and where did it come from? | Ranked sources under a character budget. The caller can open the original event. |
| `zoom` | What did a particular source say, or what are the children of this interval? | A sequence lookup returns the full source. An interval lookup returns its two halves, with summaries where available. |
| `lookup`, `verify` | What value or existence claim did this store record for this key at this revision? | All inspected keys share one read snapshot. A resolved absence and an uninspected key have different results. |
| `note`, `revise`, `redact` | Is this a new observation, a correction to a specific source, or a withdrawal? | An append preserves the old prefix. An in-place fact edit expires pins whose prefix contains the edited source. |
| `nap`, `merge` | Can the agent summarize older evidence without losing the original? | The agent supplies the summary. The store verifies the digest of the children before accepting it. |
| `model_advance`, `model_read` | What does a particular finite model retain about its input stream? | The model declares the queries and error bounds it supports. Its bounded state and the source archive can grow at different rates. |

A key expresses an exact recorded claim. Determining which key represents a natural-language question belongs to the caller. Establishing that the claim is true in the outside world requires evidence beyond TaskMem. The rewrite preserves these boundaries. The port runs locally. Section 7 specifies a distributed storage engine that can serve the same memory space from replaceable hosts. [Keyed evidence contract](api.md) · [Scientific guarantees and open questions](theory.md)

## 2. Runtime architecture

The root Cargo package uses Rust 1.97.1, edition 2024, and builds a library and two binaries. `taskmem` handles interactive commands and MCP over stdio. `taskmem-harness` installs host hooks and interprets their events. Both link the same library. A CPython extension links that library too, so a Python client can keep an in-memory database alive across calls. Extending the existing C accelerator alone would still require Python to run either executable.

### Modules and build products

Paths in this table are relative to the proposed checkout. An arrow in the figure means the caller may import the callee. The library owns the formats and operations. An executable can change how a failure appears on its wire, but the storage decision that caused the failure has one owner.

| Rust path | Responsibility and boundary | Existing implementation to port |
| --- | --- | --- |
| `src/bin/taskmem.rs`, `src/cli.rs` | Parse flags, select CLI or stdio, call the library, map errors to exit status and stdout/stderr. `--help`, `--version` and `theory catalog` complete before opening a database. | `cli.py`, `__main__.py` |
| `src/bin/taskmem-harness.rs`, `src/harness/{hooks,profile,attached}.rs` | Resolve checkout, namespace and profile owner. Validate the host event and call the scoped service. Outside a configured checkout expose the restricted profile interface. Only host-attributed user input enters the permission reducer. Recalled text stays evidence. The optional attached-conversation reader owns its child process and the size and time limits on the export. | `harness.py`, `scoped.py` |
| `src/mcp/{mod,catalog,dispatch,input,output}.rs` | Serve the v0.3 tool catalog through the official MCP SDK ([rmcp](https://github.com/modelcontextprotocol/rust-sdk)) over stdio. rmcp owns framing, negotiation and JSON-RPC dispatch. The adapter caps request size, parses typed arguments, admits and cancels store jobs, and closes stdout after a 15-second stall. | `mcp_server.py` |
| `src/domain/{evidence,model,error}.rs` | Define typed namespace, source ID, revision, read budget, model version, retry identity and public error class. Preserve OS/SQLite error origin for adapter mapping. Pure value types. | `core.py`, `evidence.py`, `model_store.py` |
| `src/service/{store,evidence,recall,summary,model,backup}.rs` | Own the store handle, admission decisions and the versioned committed-effect types consumed by the storage applier. Select one transaction or snapshot per request. Coordinate event writes, ranking, register promotion and consistent backup. The service decides whether a fallback preserves the requested answer. | `MemoryStore`, `evidence.py`, `model_store.py` |
| `src/storage/{schema,events,evidence,models}.rs`, `src/storage/io/sqlite.rs` | Validate the application ID, migrate known schemas, own connections and statements, expose current-key seeks, revision-bounded history, candidate scans and model metadata. All row IDs/sequence changes associated with a note share one commit. | `core.py`, `evidence.py`, `lazy_migration.py` |
| `src/storage/{arena,metric_index}.rs` | Arena opens a scoped slot, selects and durably protects the current half before publishing and syncing the next generation. Index validates byte ranges and geometry on a pinned file, reads candidate vectors and publishes new immutable generations. Only the arena carries authoritative state. | `register_arena.py`, `sidecar_index.py` |
| `src/features/{unicode,vector,digest}.rs`, `src/math/{metric,register,machine,temporal}.rs` | Produce versioned tokens, embeddings and canonical identity bytes. Implement bounded metric kernels, exact rational arithmetic and finite-state transitions. Port the remaining scientific families under `math` by the operation inventory. These modules take values and slices and never open a database. | `features.py`, `metric_native.py`, `registers.py`, `machines.py`, `temporal.py`, theory modules |
| `src/storage/io/filesystem.rs`, `src/platform/{locks,pipe}.rs`, `src/skills.rs` | Confine relative opens to a trusted directory, lock, write, sync and rename. Skills owns the installed-file manifest, compares user edits and publishes bundled files through the same primitives. | `register_arena.py`, `sidecar_index.py`, install scripts |
| `bindings/python/`, `bindings/metric/`, `src/ffi/metric.rs` | An independently packaged PyO3 extension preserves Python imports, exception classes and the lifetime of each store. The small Cargo workspace member `taskmem_metric` exports the C ABI as a cdylib. The wrapper delegates pointer, length and capacity checks to `ffi::metric` before calling the shared safe Rust kernel. `build-metric` returns its absolute path. | `taskmem.core.MemoryStore`, `native/metric_scan.c`, `native_build.py` |
| `manuscript/` | One Lake project for the paper, Lean sources and registered Lean executables. Build and export offline from the checked release bundle. Lean and its toolchain stay out of ordinary store requests. | `paper/`, `taskmem/formal/`, packaged proof assets |

```mermaid
flowchart TD
    CLI["CLI / MCP / harness / PyO3"] --> S["service"]
    S --> SQL["storage::events / evidence / models"]
    S --> A["storage::arena"]
    S --> I["storage::metric_index"]
    S --> F["features / math"]
    I --> F
    A --> P["storage::io::filesystem / platform"]
    I --> P
    SQL --> DB["storage::io::sqlite"]
    SQL --> D["domain"]
    F --> D
    S --> D
    B["metric cdylib"] --> ABI["ffi::metric"]
    ABI --> F
    K["skill installer"] --> P
```

`Store::note(scope, request) -> Result<WriteReceipt, StoreError>` completes a durable write before returning a receipt. `ReadView<'conn>::lookup(keys, budget) -> Result<LookupResult, StoreError>` borrows one SQLite transaction. `LookupResult` owns the revision and per-key outcomes. A metric scan accepts a validated handle tied to the opened index generation and encoder. The summary service reads an interval and its child digest for `nap`. A later `merge` re-reads the children in the write transaction, compares the supplied digest and inserts the summary on agreement. A concurrent edit forces the caller to regenerate it. The transport takes ownership of a completed `PreparedResponse` containing bytes or a private spool file. Its type has no reference to the store, a cursor or a job permit. These boundaries permit library tests of retry, ranking and revision behavior without starting a host.

### Open a store

`cli::resolve_store` resolves the explicit path and namespace, then the configured environment and defaults. A hook obtains scope from its resolved checkout. `storage::io::sqlite` applies the requested open mode. A no-create request on a missing file fails before creating a directory. Disable trusted schema before querying application objects. `storage::schema` checks application ID `0x544D454D`, schema version, allowed DDL and the namespace encoder fingerprint. A known historical schema follows the migration transaction. A foreign database, an unknown encoder or an unrecognized executable schema object fails before application writes. Only after these checks may the service return a usable store.

The current fact path is a scoped seek on `facts` followed by one event ID lookup. A pinned lookup opens a read transaction, translates the requested revision to a sequence bound, checks invalidating edits and then seeks the scoped key in history. Lexical and hybrid recall have separate candidate and scoring paths for FTS rank, phrase order, time and feedback. Exact metric recall uses the vector scan below. Across these paths the service owns the namespace, one request clock and the winning source IDs. The adapters own formatting and host protocol.

### Flow A. A fact arrives over stdio

```mermaid
sequenceDiagram
    participant C as Agent host
    participant F as mcp::frame
    participant D as mcp::dispatch
    participant S as service::evidence
    participant Q as storage::events
    participant O as stdio writer
    C->>F: tools/call note with retry key
    F->>D: Complete frame, request ID, deadline
    D->>S: Validated command and store permit
    S->>Q: BEGIN IMMEDIATE and check retry identity
    alt Same identity and payload
        Q-->>S: Existing durable receipt
    else Fresh identity
        S->>Q: Commit source, pointer, identity and revision together
        Q-->>S: Durable outcome
    else Same identity with different payload
        Q-->>S: Roll back and report conflict
    end
    S-->>D: Receipt or typed failure
    D->>O: Staged reply after connection and permit release
    O-->>C: One complete JSON-RPC frame
```

For a replay, the writer returns the previously admitted source from the retry check. Two distinct explicit operation IDs for identical fact input create two source events. Each ID keeps its own durable binding after the second source becomes current. If an in-place edit or redaction changes that source, replaying the original input conflicts. A hosted commit receipt can still identify an authorized past commit, subject to retention and current access. A receipt never restores the old source text. A mismatched payload fails before mutation. Cancellation while queued removes the job. Cancellation before commit rolls back. A lost reply after commit leaves the receipt available to a caller with the original identity. An unkeyed append has no safe automatic replay. The same service path is used by CLI and Python, without the framing queue.

Control frames, including ping and cancellation, bypass the blocking store pool. There are 16 active store jobs, 16 FIFO waiters, up to four reader connections and one writer per file-backed server. An in-memory store serializes all database work on its original connection. Each independently opened SQLite `:memory:` connection has its own database. Each connection has one owner at a time. Separate processes coordinate through SQLite locks. rmcp holds each request in memory as one line. A stdin wrapper rejects a request longer than `--max-frame-bytes` bytes before the newline (default 256 MiB, enough for a legal 128 × 64,000-character `verify` in escaped JSON), and the server then exits with an error. The same wrapper ends the session on a request nested deeper than 127 levels, which rmcp would otherwise drop without a reply. Prepare output from one snapshot, then drop the snapshot before writing to the pipe. A stopped reader cannot keep a SQLite transaction alive. A 15-second output stall closes the transport. Invalid RPC arguments return −32602. A stale revision in a valid tool call returns a tool error. The CLI maps that same stale revision to exit 2 and a storage I/O failure to exit 1.

### Flow B. Exact metric recall and index publication

```mermaid
sequenceDiagram
    participant S as service::recall
    participant Q as sqlite read view
    participant F as features::vector
    participant I as storage::metric_index
    participant M as math::metric
    S->>Q: Pin namespace revision and encoder identity
    S->>F: Encode query with that profile
    S->>I: Open generation referenced by snapshot
    alt Valid identity, layout, digests and enclosing radii
        I->>M: Cluster bounds and member vectors
    else Missing, stale or invalid derived index
        Q->>M: Exhaustive candidate IDs and source vectors
    end
    M-->>S: Ordered top k with deterministic ties
    S->>Q: Fetch source bodies for the winners
    Q-->>S: Sources from the same snapshot
```

The index reader verifies bounds on the file descriptor it uses for scanning. Before skipping a cluster it must establish that its lower bound is strictly greater than the current kth distance. Equality can still change the winning ID. Validate that each stored radius encloses the members at the stored midpoint, including legacy indices. A failed derived check switches to the exact SQL path under the same snapshot. Corruption of an authoritative source fails the request. Neither path hydrates event bodies until it has selected the winners. For the tiled reader, each tile holds at most 512 IDs and 512 rows of 128 binary64 components. The direct reader is the baseline for the adoption test in section 5.

The builder reads one revision, stages a complete index at a fresh path on the destination filesystem and syncs it. Under the SQLite writer transaction it checks source and encoder identity again. If either changed, it discards the unreferenced build. Otherwise it publishes the complete file, syncs the directory and commits the pointer. A crash before pointer commit can leave an unreferenced generation. Reclaim it only after checking committed references. An existing reader finishes on its open handle. For an in-memory database, keep the index bytes in the SQLite snapshot as an inline blob. Direct index inspection reports validation errors even where public recall can recover by scanning.

### Flow C. Advance a model, take a backup, restore it

The proposed shipping server accepts `taskmem --db FILE mcp --register-promotion auto|off`. The default, `auto`, promotes eligible models on supported hosts. Choose `off` to keep new models in SQLite. An already allocated slot remains the authoritative state of its model. A server with promotion disabled still reads and advances that slot on a capable host. On a host without arena support, both startup modes must refuse reads, advances and retries on an existing slot. Inspect the stored location without writing to a current-schema database before returning UnsupportedArena. Server startup and this refusal must leave the closed SQLite and arena files byte-identical on a quiescent store. Copying an arena-backed database to Windows does not convert its models to SQL.

1. `service::model` looks up the model definition, expected version and storage location. Compute the retry digest from the requested input. For a SQL-backed model, take the writer transaction and recheck the storage location because a competing writer may have promoted it. For a promoted register take the arena lock and re-read the active generation. Under the owning lock, validate the expected version or recognize a replay, then apply the pure transition to that authoritative payload. SQL models commit the payload, generation and digest in the transaction. For an arena replay, identical bytes can be visible after either a failed or a successful data sync. The next process cannot distinguish these outcomes. On every matching replay, keep the arena lock and re-emit the selected 64-byte half at its **same offset** with positional writes. Preserve the validated bytes verbatim, including generation, payload, receipt and checksum. Complete any short write, then require a successful data sync before returning `duplicate=true`. A write or sync error returns I/O failure without acknowledgement. The kernel does not reapply the event.
2. `storage::arena` decodes both 64-byte halves. Among valid halves choose the greatest version. On an equal version choose half zero only if both decoded records agree, including the request digest. A conflicting tie or two invalid halves fails the read. For a valid fresh advance, protect the selected generation before reusing the other half. While holding the same arena lock, validate the request, rewrite all 64 validated bytes at the selected offset and data-sync. Only after that sync succeeds may the writer put the successor in the other half and data-sync it. A failed protection step leaves the other half untouched. A failed successor step leaves the selected generation durable. This costs two 64-byte writes and two successful data syncs for one fresh advance or batch on an existing arena. A matching replay needs just the first pair. Count both phases independently. A replay leaves the other half untouched. If the selected generation was already durable, overwriting any subset of its bytes with identical bytes preserves it. If its original write was never durable, the prior acknowledged half remains available throughout repair. This argument covers torn writes that retain old or new bytes at the addressed offsets. Arbitrary damage to previously durable media requires recovery from backup. During promotion acquire the SQLite writer lock before the arena lock, sync the slot before committing its pointer, and release in reverse order. Never request the SQLite writer while holding an arena-only lock.
3. The proposed operator command `taskmem --db FILE backup NEW_DIRECTORY` opens an existing TaskMem database with creation disabled, then calls `service::backup`. A missing source fails before the command creates a directory or emits a backup receipt. An explicitly initialized empty store is a valid source. For a file-backed store the service first obtains a SQLite writer reservation, enumerates the referenced arenas, then takes their locks in sorted relative-path order. Read through a separate read-only SQLite source connection while the reservation excludes other writers. Use the SQLite backup API to copy into a separate destination connection. Hold the reservation and arena locks until the capture has copied every authoritative file and active model record. Release locks in reverse order. A capture failure leaves a private incomplete destination and cannot publish a complete manifest. Record file identities, hashes and each active model's version, payload and retry state at capture. Restore with `taskmem restore BACKUP_DIRECTORY NEW_DIRECTORY --manifest-sha256 HEX`, using the digest from the original backup receipt. The Rust backup manifest v1 lists the SQLite image, authoritative arena files, logical export digest and each model’s active state and retry identity. Restore verifies the private staging tree, durably flushes the database and every arena file after their final writes, then flushes containing directories from the sidecar directory up to the staging root. It publishes the directory without replacement and flushes the published directory and its parent before acknowledging. A failure after rename leaves an uncertain outcome that must be reconciled against the original manifest. Reopen through `Store`. Compare both the logical event export and the active model records to the captured generation. A model can advance without appending any event to the archive. Pairing yesterday's valid arena with today's SQLite file can pass an export-only check while returning the wrong model version. Treat a restore as a new local store lineage. Discard previously cached numeric revision pins and reopen a fresh view. A bare local revision number cannot detect accidental reuse across restored directories. Derived indices can be rebuilt.
4. For `:memory:`, take exclusive use of the store’s existing connection, finish prior work and verify that no transaction is open. Back up from that idle connection to a separate destination connection. The source owns its SQL model payloads and inline index. Capture the event export and active models under the same exclusive access and apply the same restore comparison. Opening another `:memory:` source would read an empty database.
5. On Windows, SQL-backed models retain the SQL transaction path. An existing authoritative POSIX arena requires a supported host. Return a capability error before modifying either file. On all hosts the service distinguishes an unsupported store from a new store before permitting creation or migration.

### Third-party Rust dependencies

These are the proposed direct production pins. The root and Python workspaces each ship a lockfile. The machine contract contains the Cargo dependency entries and native SQLite build flags. Core Rust operations use the synchronous library without loading Python or Lean. [Reproducible dependency inputs](../tests/fixtures/contract.json)

| Crate and pin | Consumer and selected features | Reason for the choice |
| --- | --- | --- |
| `rusqlite 0.37.0` | `storage::io::sqlite` and backup. Defaults off, `bundled, backup, hooks, limits`. One transitive `libsqlite3-sys 0.35.0`. | Explicit statements, online backup and access to SQLite scan counters on the same linked engine. Compile the bundled engine with `SQLITE_ENABLE_STMT_SCANSTATUS` and `SQLITE_SECURE_DELETE`. Verify FTS5, foreign keys and thread mode on the shipping binary. Enable foreign-key enforcement on every connection. |
| `clap 4.5.53` | Both binaries. Defaults off, `std, derive, help, usage, error-context`. | One parser for legacy spellings, deterministic help and syntax failures. CLI arguments never pass through a shell. |
| `serde 1.0.228`, `serde_json 1.0.145` | Domain wire types and adapters. Serde `derive`. JSON `arbitrary_precision, float_roundtrip, unbounded_depth`. | Retain large integer tokens and binary64 round trips. Enforce the contract's depth 256 before relaxing the library recursion limit. Visit large claims one at a time. The identity encoder has its own canonical-byte rules for Python compatibility. |
| `blake2b_simd 1.0.4`, `sha2 0.10.9`, `crc32c 0.6.8` | Feature hashing, canonical identities and index/file integrity, and arena records respectively. | Feature hashing sets BLAKE2b's output length to 16 at initialization. SHA-256 verifies published identities. CRC32C uses the Castagnoli polynomial expected by the register reader. |
| `num-bigint 0.4.6`, `num-rational 0.4.2`, `num-traits 0.2.19` | Scientific APIs and reference arithmetic in `math`. | Preserve exact integers, rational endpoints and domain checks. Binary64 metric ranking keeps its separately specified rounding and tie order. |
| `tempfile 3.23.0`, `flate2 1.1.5` | Private staging/spool and embedded skill/manuscript assets. Flate2 defaults off, `rust_backend`. | Stage a publishable file on the destination volume. Inflate only named packaged members, checking length and SHA-256 against the compiled catalogue before publication. |
| `rustix 1.1.2` | Unix file, lock and pipe modules. Features `fs, event, pipe, process`. | Directory-relative opens, positional I/O, advisory locking and interruptible pipe readiness keep a stalled client away from DB workers. |
| `windows-sys 0.61.2` | Windows file, lock and pipe modules. Features `Win32_Foundation, Win32_Storage_FileSystem, Win32_Security, Win32_Security_Authorization, Win32_System_IO, Win32_System_Threading, Win32_System_Pipes, Win32_System_JobObjects`. | Native file confinement, child ownership and pipe cancellation. Retain the dedicated output thread's handle so the watchdog can cancel a blocked synchronous write. Exercise this on a real Windows runner. |
| `pyo3 0.27.2` | Optional `bindings/python` only. Features `extension-module, abi3-py310`. | Provide a CPython 3.10+ stable-ABI wheel. Maturin builds the distribution. The two executables link no Python runtime. |

Use rmcp on a single-threaded Tokio runtime for the MCP transport. Blocking SQLite work runs in `spawn_blocking` behind semaphores, so admission, cancellation and the instant a transaction is released stay explicit. Black-box tests drive the shipped binary over stdio and compare it with the Python server. SQLite provides cross-process serialization, WAL and query planning. An ORM would obscure the keyed seek and row-visit counts that the latency contract measures. Keep versioned NFKC, casefold and word-character tables with the encoder. New stores select Unicode 15.1.0. Existing stores select the matching published fingerprint. Changing a system Unicode library must never silently change a stored vector. [SQLite adapter](https://docs.rs/rusqlite/0.37.0/rusqlite/) · [BLAKE2b parameters](https://docs.rs/blake2b_simd/1.0.4/blake2b_simd/struct.Params.html) · [PyO3 packaging](https://pyo3.rs/v0.27.2/building-and-distribution.html) · [Windows pipe cancellation](https://learn.microsoft.com/en-us/windows/win32/api/ioapiset/nf-ioapiset-cancelsynchronousio)

A disposable Linux Cargo build resolved these pins and ran bundled SQLite 3.50.2 with FTS5 MATCH and the required scan, deletion, foreign-key and thread build options. It also checked the BLAKE2b-128 and CRC32C vectors and exact rational reduction, and imported the compiled PyO3 extension in CPython. A second Cargo probe type-checked the synchronous I/O cancellation signature against the selected Windows features for x86_64-pc-windows-msvc. Native pipe cancellation, packaging on each target and the installed Rust product still require release tests.

## 3. Following a fact through a lost reply and an edit

Consider a fresh namespace. Values in this example are strings. All IDs, revisions and outcomes below were replayed on the frozen Python reference.

| Step | Operation | What the next process observes |
| --- | --- | --- |
| 1 | Admit `service.port=8080` with idempotency key `install-1`. The reply is lost after commit. | The event exists at ID 1, sequence 0. |
| 2 | Reopen and resend the same payload with `install-1`. | The receipt returns ID 1, sequence 0 and `duplicate=true`. A lookup at revision 0 returns 8080 with source ID 1. |
| 3 | Append `service.port=8443` with a new write. | ID 2 supersedes ID 1. A current lookup at revision 1 returns 8443. A reader pinned to revision 0 still gets 8080. |
| 4 | Revise the text of sequence 0 in place to `8081`. | A fresh lookup at revision 2 still returns 8443 from ID 2. Both older pins now fail because both prefixes included the edited event. |

The `events` table holds each source and its namespace sequence. The `facts` table points each key to its current event. The `fact_edits` table records which source sequence an edit invalidated. The current pointer answers today’s question cheaply. The history and edit records determine whether yesterday’s answer can still be reconstructed.

An append takes the SQLite writer lock with `BEGIN IMMEDIATE`. The event, current-fact pointer, retry identity and revision updates commit in one transaction. A conflicting reuse of an idempotency key returns an error. Without a key, the disconnected client cannot tell whether the append committed. The adapters leave that decision with the caller. Resending an ordinary note can create a second event. Sending the identical value for a still-current fact can return the existing source. Neither outcome proves whether this caller’s first request committed.

A client that needs the first fact calls `lookup(keys=["service.port"], revision=0, max_reads=1)`. After step 3 it receives the old value and its source. After step 4 the same call fails. Silently updating the pin would turn a check on a past decision into an answer about today.

A keyed reader takes one SQLite snapshot before inspecting any keys. It checks the requested revision, converts it to a sequence bound, and looks up the facts visible at that bound. One distinct key costs one logical probe, including a probe that finds no fact. With `max_reads=0`, looking up `service.port` returns `partial` with a null answer. That budget says nothing about disk reads or CPU time. The design measures those costs separately. [Revision and budget semantics](revisions.md)

## 4. What survives a crash

| Storage | Contents | What happens after an interrupted write |
| --- | --- | --- |
| SQLite, schema 4 | Events, current facts, edit history, scopes, retry identities and model metadata. | A process reopening the database sees the committed transaction or the previous state. An acknowledged mutation must survive. |
| `.tmreg` register arena | The authoritative payload of a model after promotion to an arena slot. SQLite identifies the slot. | Use the newest valid half. Reject conflicting records at the same generation or a pair without a valid half. |
| `.tmidx` metric index | A derived search index for a particular source state and encoder. | Validate identity, layout and bounds. Public metric recall uses the exact scan if the index is stale or damaged. Direct index validation reports the error. |

These files have different recovery rules because losing a search index costs time, while losing the current register can lose information. For namespace N the register lives at `<db>.sidecars/<first 16 hex digits of SHA-256 of UTF-8 N>.tmreg`. An arena record has two 64-byte halves. The writer protects and syncs the selected half, then fills the inactive half and syncs it before acknowledging the new version. On promotion it initializes the slot durably before committing the SQLite pointer. Promotion and coordinated backup take the SQLite writer lock before the arena lock. An arena-only update never takes those locks in reverse order. Linux, WSL2 and macOS use the supported file-locking path. Windows can run SQLite-backed models. Opening an existing authoritative POSIX arena on Windows returns the capability error before touching the payload.

An index builder reads one source state, writes and syncs a temporary file, then checks the source identity again before publishing. A reader can finish on its open file. For a newly written version-2 index, its stored enclosing radius must cover every member at the stored midpoint. A legacy radius can round inward. The reader must establish the bound before using it to skip candidates, or use the exact path. This is why accepting a checksum alone would be insufficient. [Binary layouts, numerical cases and recovery contracts](../tests/fixtures/contract.json)

A stalled MCP client must also be able to lose its connection without holding the database open. The server has at most four reader connections, one writer, 16 active store jobs and 16 queued jobs. It serializes a reply from one snapshot into bounded staging, releases the transaction and permit, then lets a single output writer drain the frame. A write that makes no progress for 15 seconds closes that transport, including when the first byte is blocked. Other processes can continue using the store. [Recovery suite](../tests/recovery.rs)

## 5. Where the time goes

A warm WSL2 prototype run gives a reason to optimize the exact metric scan. Across four queries on 100,000 trained notes, median latency ranged from 182 to 188 ms with Python and 19 to 21 ms with the optional C filter. Both paths still visited all 100,000 vectors. On a separate tokenless query the filter took 204 ms against 202 ms for Python. The first result justifies moving arithmetic out of the interpreter. The tokenless trace gives no speedup. The exhaustive path has its own latency and memory budgets. The experiment measured retrieval on one machine. Agent task success needs its own evaluation. [Prototype measurements in the manuscript](../manuscript/paper/causal_memory.tex)

The absolute latency and footprint gates use the declared `linux-reference` host, x86-64 Linux or WSL2 with at least four logical cores and a local SSD on the native Linux filesystem. Record its CPU, memory, kernel, filesystem and power mode before sampling. Run both artifacts on that host. For key seeks and operation allocations, run ten warmups followed by 100 measured requests for each hot case and variant in each run. Startup and fixed-trace workloads keep their own counts.

### Exact and approximate search

An approximate nearest-neighbor index could reduce the work per query, but the existing metric API promises the exact ordered top results. Reranking only the candidates an approximate index returns cannot recover a winner it missed. This port keeps an exhaustive reader and permits pruning when a bound proves that every skipped candidate loses.

For a current value, `read_fact` seeks its key in `facts` and loads the event by ID. In a store with N events, those B-tree lookups take O(log N) index work. A revision-pinned `lookup` uses the keyed event history and can visit older versions. A flat metric scan can take O(128 × N) arithmetic even if it returns one winner. For lexical and hybrid recall, stream the actual text required by the scoring rule. For metric recall, score IDs and coordinates first, retain a bounded set of winners, and fetch their event bodies after selection. An equal-distance candidate can win on the source-ID tie break. Pruning is valid only when a certified lower bound strictly exceeds the cutoff.

At 100,000 events, 128 binary64 coordinates per event occupy 102.4 MB before IDs or text. The 32 MiB scan budget rules out a second full copy. The direct reader uses bounded positional reads. A second design copies IDs and coordinates into tiles of at most 512 rows and uses the same scalar distance routine. Keep the direct reader unless the tile wins on the matched trace after charging conversion time. Across 100 calls, 200 ms of setup adds 2 ms per call. A 9 ms tiled query then costs 11 ms against a 10 ms direct query. Extra caches face the same comparison and need a byte limit and an invalidation rule. A simpler indexed seek wins that decision whenever it meets the target without extra state.

| Release target | How to test it |
| --- | --- |
| Warm current-key lookup p95 ≤10 ms at 100,000 events | Check the query plan and authoritative probes on fresh and migrated stores. Measure cold startup separately. |
| Exact retrieval and durable mixed writes p95 ≤1.10× the paired Python oracle | Run paired Rust and Python workloads on the same host, data and sync policy. Compare indexed and exhaustive metric runs separately. For mixed traffic compare reads and writes separately. |
| Exact scan adds ≤32 MiB resident memory at 100,000 events | Include resident file pages. Exercise a flat index and check ordered IDs and distance bits against exhaustive search. |
| Cold `--version` p95 ≤50 ms and idle MCP RSS ≤40 MiB | Start 100 fresh processes for the latency test. Measure the initialized process tree after five idle seconds. |

A speedup that changes an answer or loses an acknowledged write fails release. The base text trace has 100 lexical and 100 hybrid calls per variant. The many-token trace adds 100 BM25 and 100 ranked wake calls. Report each mode on the trace that actually exercises it. Keep benchmark drivers, corpora and raw samples under the Git-ignored `.local/benchmarks/`.

## 6. Installation, cutover and rollback

A release archive supplies both executables, the license, the portable skill and the assets needed for offline export. A source checkout installs with `cargo install --locked --path .`. Installing the binary leaves the user's projects and agent configuration alone. To install the skill for one Claude project, the proposed command is `taskmem skills install --target claude --scope project`. It publishes the bundled skill under `.claude/skills/taskmem/` and records which files it owns. Codex and portable agents use `.agents/skills/taskmem/`. Project scope resolves paths relative to the checkout root before any write. User scope resolves the same relative paths against the user’s home directory. For example, a Codex user install lands at `~/.agents/skills/taskmem/` and a Claude user install at `~/.claude/skills/taskmem/`. Report the resolved destination on dry run and install. Codex and agents are aliases for the same portable skill in a given scope. They share one manifest. Either alias can uninstall it, with the same protection for user edits. A repeat install is safe. A conflict preserves the user's edited files. MCP registration remains an explicit step. The binary and skill have separate install steps, as in the UI SDK. RTK likewise gives the user an explicit host initialization step. The bundled TaskMem skill can install offline. [UI SDK installation](https://raw.githubusercontent.com/vercel-labs/ui/main/README.md) · [RTK installation and host setup](https://github.com/rtk-ai/rtk)

These commands describe the Rust release. The repository README documents installation of the current implementation.

### Why keep the on-disk formats?

Rust keeps SQLite application ID `0x544D454D`, schema version 4 and the recognized historical migrations. A new file format would make rollback depend on an export/import conversion at the moment users most need their data. Keeping the format allows an old reader to reopen a compatible store. The cost is that Rust inherits old migration paths, register layouts and floating-point behavior. Historical fixtures, including real writer output, belong in the release tests. [Historical schemas](../tests/fixtures/schemas.json)

### Release sequence

1. **Before building the port**, freeze the Python and Lean reference, including uncommitted work. Map each public command, tool, import and scientific operation to its Rust entry point and conformance vector. The compatibility reference is the 297-file manifest `6e09f6ca2ac93c2d583f2d5a554015391eebd9a7f92339beada42b4c84ba2f49`.
2. **Build and compare on disposable stores.** Exercise old writer → Rust reader and Rust writer → old reader for shared formats. Kill writers at SQL commit, arena sync and index publication. Recover in another process. Install the archive and build from source on Linux, WSL2, macOS and Windows. Ordinary operation must work in an empty home without a compiler, Python, a server account or network access.
3. **Move the paper and proof sources into one Lake project under `manuscript/`.** Build it there and again from a clean export. Rust must reproduce the scientific operation's domain checks, ordering and rounding on shared vectors. For a clockless binary stream at decay 1/4 and tolerance 13/32, the exact minimum at horizon two is six states. At horizon eight the proved minimum lies between 34 and 64 states. An agent answering questions more accurately from memory would be a separate empirical claim. [Paper-to-implementation map](theory.md)
4. **Switch the default executables** after the installed workflows, migrations, recovery tests, Lean build and local performance runs pass. Preserve a consistent SQLite backup and its authoritative register files before an irreversible change. Verify a backup by restoring to a new destination and comparing the logical export and the active model state. Check the designated rollback executable itself. A writable rollback for existing or promotable arena models requires the format round trip and passing both the matching-replay and interrupted-successor recovery cases on that executable. The frozen Python runtime fails the matching-replay and interrupted-successor cases. The release coordinator binds the proposed fallback on each target to a separately verified inventory of its executable and runtime files. Windows tests the designated runtime on a SQL-only store and verifies that it refuses writable use of authoritative POSIX arenas. The two-half arena recovery tests run on POSIX-capable hosts. In that situation keep the authoritative store protected from writes. Use an enforced read-only reader or inspect a disposable verified copy until a qualified writer is available. An old binary that writes during open must only receive the copy. Restore a backup when the store itself needs recovery. A restore returns to the backup’s point in time, so later writes require separate reconciliation.

### What remains to measure

Two questions remain for implementation. How much of the 32 MiB memory budget does the SQLite pager consume during a flat scan with long text bodies? Can a client that stops reading its reply delay an independent writer past its deadline? The first needs process-resident memory and I/O measurements. The second needs the installed transport and a competing process on the same store. Use the matched scan measurements to decide whether to ship the tiled reader.

The integration maintainer owns the public interfaces, data-format compatibility and the cutover decision. Any lost write, scope leak, wrong certified answer or unverified migration stops cutover. [Machine contract](../tests/fixtures/contract.json)

## 7. Distributed memory storage

A memory space should outlive the machine that stores its hot copy. The design target is a storage service that many bots, applications and devices can use independently. One logical history belongs to a **space**. Serving nodes can move, disappear, or be added without changing the space ID, rewriting citations, or assigning a permanent VM to every user.

**Current boundary.** Today a bot can embed the Python store or access it through local stdio. A bot server can expose that store to its clients. For a complete backup of the prototype, stop writers, take a consistent SQLite backup and copy its matching .sidecars directory before resuming. Restore them together. The distributed design below changes where a write commits. It is a proposed storage backend with its own failure and performance tests. The local Rust port retains its offline filesystem contract. Its service/storage boundary must allow the same admitted effects to be applied on another node without rerunning the bot, assigning different IDs or reading the clock again.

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

The Rust boundary has three owners. The service admits a typed request against a pinned view and supplies explicit IDs and timestamps. The publication backend orders and commits the effects. The journal decoder and applier verify committed effects and materialize them. The hosted adapter needs immutable puts, strong head reads, conditional head replacement and ranged object reads. These storage capabilities belong below the service. Cloud SDK dependencies belong to a separately qualified adapter. Local publication can still use the current SQLite and arena rules. The remote publisher cannot acknowledge a local `MemoryStore.note` commit and subsequently try to ship it. The embedded release gates this boundary with `service/effects/two-materializers`. Two stores with different clocks and allocator positions apply the same committed changes without contacting a provider. They must reproduce source 27, its assigned timestamps, its citation bytes, the edit that invalidates a pin, and the model-only change at position 43. The release comparison includes complete operation receipts.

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

The Python store is usable today. The embedded Rust port and the hosted backend are both design work, with separate acceptance tests. The distributed design has no deployed TaskMem backend in this checkout. The first distributed milestone is two independent Rust processes publishing to one real bucket and a third process recovering exact facts, model state and receipts after both local disks are discarded.
