//! TaskMem's stdio MCP adapter. rmcp owns framing, negotiation and JSON-RPC dispatch.
mod catalog;
mod database;
use database::Database;
mod dispatch;
mod events;
mod input;
mod output;
mod refresh;
use refresh::Refresher;

pub use input::DEFAULT_MAX_FRAME_BYTES;

use crate::{
    domain::{ErrorClass, StoreError, StoreResult},
    service::{StoreConfig, passive::RecallTrace},
};
use rmcp::{
    ErrorData, RoleServer, ServerHandler, ServiceExt,
    model::{
        CallToolRequestParams, CallToolResponse, CallToolResult, ContentBlock, CustomNotification,
        CustomRequest, CustomResult, ErrorCode, ExtensionCapabilities, Implementation,
        ListToolsResult, PaginatedRequestParams, ServerCapabilities, ServerConfig,
        ServerNotification, Tool,
    },
    service::{QuitReason, RequestContext},
};
use serde_json::{Value, json};
use std::{
    sync::Arc,
    time::{Duration, Instant},
};
use tokio::sync::{Notify, Semaphore};

#[derive(Debug, Default, Clone, Copy, PartialEq, Eq, clap::ValueEnum)]
pub enum ToolMode {
    #[default]
    Core,
    Full,
}

/// The `mcp --tools` value: a frozen tool mode plus the optional coordination tools.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub struct ToolSelection {
    pub mode: ToolMode,
    pub coordination: bool,
}

impl ToolSelection {
    pub fn parse(s: &str) -> Result<Self, String> {
        let mut mode = None;
        let mut coordination = false;
        for part in s.split(',').map(str::trim) {
            let next = match part {
                "core" => ToolMode::Core,
                "full" => ToolMode::Full,
                "coordination" if !coordination => {
                    coordination = true;
                    continue;
                }
                "coordination" => return Err("coordination is listed more than once".into()),
                _ => {
                    return Err(format!(
                        "invalid tool set '{part}'; use core, full and/or coordination"
                    ));
                }
            };
            if mode.replace(next).is_some() {
                return Err("choose one of core or full".into());
            }
        }
        Ok(Self {
            mode: mode.unwrap_or_default(),
            coordination,
        })
    }
}

/// Startup options for the stdio server.
#[derive(Debug, Clone)]
pub struct ServeOptions {
    pub tools: ToolMode,
    /// Advertise the lease and change-cursor tools, fact preconditions and the
    /// `io.modelcontextprotocol/events` extension.
    pub coordination: bool,
    /// Largest accepted request, in bytes before the newline.
    pub max_frame_bytes: u64,
    /// Canonical repository the server is bound to; profile, wake and read counts default to it.
    pub repository: Option<String>,
    /// Serve only the `profile` tool, for a host outside any repository.
    pub profile_only: bool,
}

impl Default for ServeOptions {
    fn default() -> Self {
        Self {
            tools: ToolMode::Core,
            coordination: false,
            max_frame_bytes: DEFAULT_MAX_FRAME_BYTES,
            repository: None,
            profile_only: false,
        }
    }
}

const MAX_ADMITTED: u32 = 32;
/// Concurrent `events/stream` requests. Streams are exempt from the request cap.
const MAX_STREAMS: usize = 8;
/// Fallback interval at which a stream checks for writes from other processes.
const STREAM_POLL: Duration = Duration::from_secs(1);

struct Server {
    database: Arc<Database>,
    refresher: Arc<Refresher>,
    tools: Vec<Tool>,
    repository: Option<Arc<str>>,
    instructions: String,
    admitted: Arc<Semaphore>,
    readers: Arc<Semaphore>,
    writer: Arc<Semaphore>,
    trace: Arc<RecallTrace>,
    coordination: bool,
    streams: Arc<Semaphore>,
    /// Woken after each local write so streams deliver without waiting for the next poll.
    changed: Arc<Notify>,
}

impl Server {
    fn new(config: StoreConfig, options: &ServeOptions) -> Self {
        let database = Database::new(config, !options.profile_only);
        Self {
            refresher: Arc::new(Refresher::new(&database, !options.profile_only)),
            database: Arc::new(database),
            tools: catalog::tools(options.tools, options.coordination, options.profile_only),
            repository: options.repository.as_deref().map(Arc::from),
            instructions: catalog::instructions(
                options.tools,
                options.coordination,
                options.profile_only,
            ),
            admitted: Arc::new(Semaphore::new(MAX_ADMITTED as usize)),
            readers: Arc::new(Semaphore::new(4)),
            writer: Arc::new(Semaphore::new(1)),
            trace: Arc::new(RecallTrace::default()),
            coordination: options.coordination && !options.profile_only,
            streams: Arc::new(Semaphore::new(MAX_STREAMS)),
            changed: Arc::new(Notify::new()),
        }
    }

    /// Reads one events page on a reader connection, holding the lane permit only for the read.
    async fn read_events(
        &self,
        subscription: Arc<events::Subscription>,
        after: Option<i64>,
    ) -> StoreResult<events::Page> {
        let read = !self.database.in_memory();
        let lane = if read { &self.readers } else { &self.writer };
        let permit = lane.clone().acquire_owned().await.expect("open semaphore");
        let database = self.database.clone();
        tokio::task::spawn_blocking(move || {
            let _permit = permit;
            database.with_store(read, |store| events::read(store, &subscription, after))
        })
        .await
        .map_err(|e| StoreError::internal(e.to_string()))?
    }

    async fn poll(
        &self,
        params: Option<Value>,
        context: &RequestContext<RoleServer>,
    ) -> Result<CustomResult, ErrorData> {
        let subscription = Arc::new(events::parse(params)?);
        let _admitted = self
            .admitted
            .clone()
            .try_acquire_owned()
            .map_err(|_| store_error(StoreError::busy("store queue is full")))?;
        let after = subscription.cursor;
        tokio::select! {
            _ = context.ct.cancelled() => Err(store_error(StoreError::deadline_exceeded("request cancelled"))),
            page = self.read_events(subscription, after) => page
                .map(|page| CustomResult(events::poll_result(page)))
                .map_err(store_error),
        }
    }

    /// Serves `events/stream` until the client cancels the request or the transport closes.
    async fn stream(
        &self,
        params: Option<Value>,
        context: RequestContext<RoleServer>,
    ) -> Result<CustomResult, ErrorData> {
        let subscription = Arc::new(events::parse(params)?);
        let _stream = self
            .streams
            .clone()
            .try_acquire_owned()
            .map_err(|_| events::exhausted(MAX_STREAMS))?;
        let meta = json!({ events::SUBSCRIPTION_ID: context.id });
        let opened = tokio::select! {
            biased;
            _ = context.ct.cancelled() => return Ok(CustomResult(json!({"resultType": "complete"}))),
            page = self.read_events(subscription.clone(), subscription.cursor) => page.map_err(store_error)?,
        };
        let mut cursor = match subscription.cursor {
            Some(cursor) if !opened.truncated => cursor,
            _ => opened.cursor,
        };
        let heartbeat = Duration::from_millis(subscription.heartbeat_ms);
        let send = |method: &'static str, params: Value| {
            context
                .peer
                .send_notification(ServerNotification::CustomNotification(
                    CustomNotification::new(method, Some(params)),
                ))
        };
        let active = |cursor: i64, truncated: bool| {
            json!({
                "cursor": cursor.to_string(),
                "truncated": truncated,
                "heartbeatMs": subscription.heartbeat_ms,
                "_meta": meta,
            })
        };
        if send(
            "notifications/events/active",
            active(cursor, opened.truncated),
        )
        .await
        .is_err()
        {
            return Ok(CustomResult(json!({"resultType": "complete"})));
        }
        let mut quiet_since = Instant::now();
        loop {
            let notified = self.changed.notified();
            tokio::pin!(notified);
            notified.as_mut().enable();
            let mut more = false;
            let page = tokio::select! {
                biased;
                _ = context.ct.cancelled() => break,
                page = self.read_events(subscription.clone(), Some(cursor)) => page,
            };
            let delivered = match page {
                Ok(page) => {
                    more = page.has_more;
                    let mut sent = Ok(());
                    if page.truncated {
                        sent = send("notifications/events/active", active(page.cursor, true)).await;
                    }
                    let delivered = !page.events.is_empty();
                    for mut event in page.events {
                        if sent.is_err() {
                            break;
                        }
                        event["_meta"] = meta.clone();
                        sent = send("notifications/events/event", event).await;
                    }
                    cursor = page.cursor;
                    sent.map(|()| delivered)
                }
                Err(error) => send(
                    "notifications/events/error",
                    json!({"error": error_body(&error), "_meta": meta}),
                )
                .await
                .map(|()| false),
            };
            match delivered {
                Err(_) => break,
                Ok(true) => quiet_since = Instant::now(),
                Ok(false) if quiet_since.elapsed() >= heartbeat => {
                    let beat = json!({"cursor": cursor.to_string(), "_meta": meta});
                    if send("notifications/events/heartbeat", beat).await.is_err() {
                        break;
                    }
                    quiet_since = Instant::now();
                }
                Ok(false) => {}
            }
            if more {
                continue;
            }
            let wait = STREAM_POLL.min(heartbeat.saturating_sub(quiet_since.elapsed()));
            tokio::select! {
                _ = context.ct.cancelled() => break,
                _ = &mut notified => {}
                _ = tokio::time::sleep(wait) => {}
            }
        }
        Ok(CustomResult(json!({"resultType": "complete"})))
    }

    async fn execute(
        &self,
        tool: Tool,
        request: CallToolRequestParams,
        ctx: &RequestContext<RoleServer>,
    ) -> StoreResult<serde_json::Value> {
        let admitted = self
            .admitted
            .clone()
            .try_acquire_owned()
            .map_err(|_| StoreError::busy("store queue is full"))?;
        let cancel = ctx.ct.child_token();
        let passive_cancel = cancel.clone();
        let guard = cancel.clone().drop_guard();
        if tool.name == "stats" {
            // Peer servers must be free to take their own writer permits while
            // two simultaneous stats calls wait for each other's read counts.
            let database = self.database.clone();
            let waiting = cancel.clone();
            tokio::task::spawn_blocking(move || {
                database.synchronize_peers(|| waiting.is_cancelled())
            })
            .await
            .map_err(|e| StoreError::internal(e.to_string()))??;
        }
        let read = tool.annotations.as_ref().and_then(|a| a.read_only_hint) == Some(true)
            && tool.name != "stats"
            && !self.database.in_memory();
        let lane = if read { &self.readers } else { &self.writer };
        let connection = lane.clone().acquire_owned().await.expect("open semaphore");
        let database = self.database.clone();
        let repository = self.repository.clone();
        let trace = Arc::clone(&self.trace);
        let outcome = tokio::task::spawn_blocking(move || {
            // Keep the permits through rollback and hook removal if the caller cancels.
            let _permits = (admitted, connection);
            if cancel.is_cancelled() {
                return Err(StoreError::deadline_exceeded("request cancelled"));
            }
            let arguments = request.arguments.unwrap_or_default();
            dispatch::execute(&tool, arguments, |call| {
                database.with_store(read, |store| {
                    let progress = cancel.clone();
                    let commit = cancel.clone();
                    let result = (|| {
                        store
                            .raw_conn_mut()
                            .progress_handler(256, Some(move || progress.is_cancelled()))?;
                        store
                            .raw_conn_mut()
                            .commit_hook(Some(move || commit.is_cancelled()))?;
                        if tool.name == "stats" {
                            database.flush(store)?;
                        }
                        dispatch::run(call, store, repository.as_deref(), &trace)
                    })();
                    store
                        .raw_conn_mut()
                        .progress_handler(0, None::<fn() -> bool>)?;
                    store.raw_conn_mut().commit_hook(None::<fn() -> bool>)?;
                    let outcome = result?;
                    let counted = match tool.name.as_ref() {
                        "wake" => Some(("wake", "items")),
                        "recall" => Some(("recall", "matches")),
                        _ => None,
                    };
                    if let Some((name, field)) = counted {
                        database.record(
                            name,
                            outcome.value[field]
                                .as_array()
                                .is_some_and(|items| !items.is_empty()),
                            outcome.value["profile"]["repository"]
                                .as_str()
                                .or(repository.as_deref()),
                        );
                    }
                    Ok(outcome)
                })
            })
        })
        .await
        .map_err(|err| StoreError::internal(err.to_string()))?;
        guard.disarm();
        let outcome = outcome?;
        self.write_passive(outcome.passive, move || passive_cancel.is_cancelled())
            .await;
        Ok(outcome.value)
    }

    async fn write_passive(
        &self,
        passive: Vec<crate::service::passive::PassiveLabel>,
        cancelled: impl Fn() -> bool + Clone + Send + 'static,
    ) {
        if passive.is_empty() || self.database.read_only() {
            return;
        }
        let Ok(permit) = self.writer.clone().try_acquire_owned() else {
            return;
        };
        let database = Arc::clone(&self.database);
        let _ = tokio::task::spawn_blocking(move || {
            let _permit = permit;
            if cancelled() {
                return;
            }
            let _ = database.with_store(false, |store| {
                let progress = cancelled.clone();
                store.raw_conn_mut().progress_handler(256, Some(progress))?;
                store.record_passive_labels(&passive);
                store
                    .raw_conn_mut()
                    .progress_handler(0, None::<fn() -> bool>)?;
                Ok(())
            });
        })
        .await;
    }
}

fn error_code(error: &StoreError) -> ErrorCode {
    match error.class {
        ErrorClass::Invalid | ErrorClass::Json => ErrorCode::INVALID_PARAMS,
        _ => ErrorCode::INTERNAL_ERROR,
    }
}

fn error_body(error: &StoreError) -> Value {
    json!({"code": error_code(error).0, "message": error.to_string()})
}

fn store_error(error: StoreError) -> ErrorData {
    ErrorData::new(error_code(&error), error.to_string(), None)
}

fn timeout(name: &str, context: &RequestContext<RoleServer>) -> Result<Duration, ErrorData> {
    let Some(value) = context.meta.get("taskmem.local/timeoutMs") else {
        return Ok(Duration::from_secs(120));
    };
    let max = if matches!(name, "consolidate" | "model_advance_batch") {
        3_600_000
    } else {
        120_000
    };
    value.as_u64().filter(|n| (1..=max).contains(n)).map(Duration::from_millis)
        .ok_or_else(|| ErrorData::invalid_params("taskmem.local/timeoutMs must be an integer from 1 to 120000, or to 3600000 for consolidate and model_advance_batch", None))
}

impl ServerHandler for Server {
    fn get_info(&self) -> ServerConfig {
        let mut capabilities = ServerCapabilities::builder().enable_tools().build();
        if self.coordination {
            let mut extensions = ExtensionCapabilities::new();
            extensions.insert(events::EXTENSION.into(), events::settings());
            capabilities.extensions = Some(extensions);
        }
        ServerConfig::new(capabilities)
            .with_server_info(Implementation::new("TaskMem", crate::VERSION))
            .with_instructions(self.instructions.clone())
    }
    async fn list_tools(
        &self,
        _: Option<PaginatedRequestParams>,
        _: RequestContext<RoleServer>,
    ) -> Result<ListToolsResult, ErrorData> {
        Ok(ListToolsResult::with_all_items(self.tools.clone()))
    }
    async fn call_tool(
        &self,
        request: CallToolRequestParams,
        context: RequestContext<RoleServer>,
    ) -> Result<CallToolResponse, ErrorData> {
        let name = request.name.clone();
        let deadline = timeout(&name, &context)?;
        let Some(tool) = self.tools.iter().find(|t| t.name == name) else {
            return Err(ErrorData::invalid_params(
                format!("Unknown tool: {name}"),
                None,
            ));
        };
        self.refresher.touch();
        let value = tokio::select! {
            _ = context.ct.cancelled() => Err(StoreError::deadline_exceeded("request cancelled")),
            value = tokio::time::timeout(deadline, self.execute(tool.clone(),request,&context)) =>
                value.unwrap_or_else(|_| Err(StoreError::deadline_exceeded("request deadline exceeded"))),
        };
        let result = match value {
            Ok(value) => {
                if tool.annotations.as_ref().and_then(|a| a.read_only_hint) != Some(true) {
                    self.changed.notify_waiters();
                }
                let content =
                    ContentBlock::text(serde_json::to_string(&value).expect("JSON value"));
                let mut result = CallToolResult::success(vec![content]);
                result.structured_content = Some(value);
                result
            }
            Err(error) => {
                let mut result = CallToolResult::error(vec![ContentBlock::text(format!(
                    "Error executing tool {name}: {error}"
                ))]);
                // Typed conflicts carry the current state so a caller can retry without a read.
                result.structured_content = error.detail.map(|detail| *detail);
                result
            }
        };
        Ok(result.into())
    }

    async fn on_custom_request(
        &self,
        request: CustomRequest,
        context: RequestContext<RoleServer>,
    ) -> Result<CustomResult, ErrorData> {
        match request.method.as_str() {
            "events/list" if self.coordination => Ok(CustomResult(events::list())),
            "events/poll" if self.coordination => self.poll(request.params, &context).await,
            "events/stream" if self.coordination => self.stream(request.params, context).await,
            _ => Err(ErrorData::new(
                ErrorCode::METHOD_NOT_FOUND,
                "Method not found",
                None,
            )),
        }
    }
}

pub async fn serve(
    config: StoreConfig,
    options: ServeOptions,
) -> Result<(), Box<dyn std::error::Error>> {
    let max_frame_bytes = options.max_frame_bytes;
    let (stdin, stdout) = rmcp::transport::stdio();
    let (input, rejected) = input::Input::new(stdin, max_frame_bytes);
    let (output, failure) = output::Output::new(stdout);
    let server = Server::new(config, &options);
    let admitted = server.admitted.clone();
    let writer = server.writer.clone();
    let database = server.database.clone();
    let readers = server.readers.clone();
    let refresher = server.refresher.clone();
    let flush = || async {
        let permit = writer
            .clone()
            .acquire_owned()
            .await
            .expect("open semaphore");
        if database.flush_due()? {
            let database = database.clone();
            tokio::task::spawn_blocking(move || {
                let _permit = permit;
                database.with_store(false, |store| database.flush(store))
            })
            .await
            .map_err(|e| StoreError::internal(e.to_string()))??;
        }
        Ok::<(), StoreError>(())
    };
    let maintenance = async {
        loop {
            tokio::time::sleep(Duration::from_secs(2)).await;
            if let Err(e) = flush().await {
                eprintln!("TaskMem read count flush failed: {e}");
            }
            refresher.tick(&database, &readers);
        }
    };
    let session = async move {
        let service = server.serve((input, output)).await?;
        if let QuitReason::JoinError(error) = service.waiting().await? {
            return Err(error.into());
        }
        Ok(())
    };
    let result: Result<(), Box<dyn std::error::Error>> = tokio::select! {
        Ok(kind) = failure => Err(std::io::Error::from(kind).into()),
        result = session => result,
        _ = maintenance => unreachable!(),
    };
    // Join any snapshot rebuild on every exit path; `serve` callers drop the runtime
    // without waiting for blocking tasks.
    refresher.stop().await;
    if let Some(rejection) = rejected.get() {
        return Err(rejection.to_string().into());
    }
    result?;
    // EOF can race a blocking request or a timer flush whose future was dropped.
    let _drained = admitted
        .acquire_many(MAX_ADMITTED)
        .await
        .expect("open semaphore");
    flush().await?;
    Ok(())
}

/// Run the stdio MCP server synchronously on a dedicated single-threaded Tokio runtime.
pub fn serve_stdio_blocking(config: StoreConfig, options: ServeOptions) -> StoreResult<()> {
    let runtime = tokio::runtime::Builder::new_current_thread()
        .enable_all()
        .build()?;
    let result = runtime.block_on(serve(config, options));
    // Tokio stdio can have a blocking read outstanding after a transport failure.
    runtime.shutdown_background();
    result.map_err(|e| StoreError::internal(e.to_string()))
}
