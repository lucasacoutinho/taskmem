//! TaskMem's stdio MCP adapter. rmcp owns framing, negotiation and JSON-RPC dispatch.
mod catalog;
mod dispatch;
mod input;
mod output;

pub use input::DEFAULT_MAX_FRAME_BYTES;

use crate::{
    domain::{StoreError, StoreResult},
    service::{OpenMode, Store, StoreConfig},
};
use rmcp::{
    ErrorData, RoleServer, ServerHandler, ServiceExt,
    model::{
        CallToolRequestParams, CallToolResponse, CallToolResult, ContentBlock, Implementation,
        ListToolsResult, PaginatedRequestParams, ServerCapabilities, ServerConfig, Tool,
    },
    service::{QuitReason, RequestContext},
};
use std::{
    sync::{Arc, Mutex},
    time::Duration,
};
use tokio::sync::Semaphore;

struct Database {
    config: StoreConfig,
    initialized: Mutex<bool>,
}

impl Database {
    fn open(&self, read_only: bool) -> StoreResult<Store> {
        // Only the first store operation may need to initialize or migrate. It
        // finishes before any other connection opens, including read-only ones.
        let mut ready = self
            .initialized
            .lock()
            .map_err(|_| StoreError::internal("database initialization interrupted"))?;
        if !*ready {
            let store = Store::open(self.config.clone())?;
            if !read_only {
                *ready = true;
                return Ok(store);
            }
            store.close()?;
            *ready = true;
        }
        drop(ready);
        let mut config = self.config.clone();
        config.mode = if read_only {
            OpenMode::ReadOnlyExisting
        } else {
            OpenMode::ReadWriteExisting
        };
        Store::open(config)
    }
}

/// Startup options for the stdio server.
#[derive(Debug, Clone)]
pub struct ServeOptions {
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
            max_frame_bytes: DEFAULT_MAX_FRAME_BYTES,
            repository: None,
            profile_only: false,
        }
    }
}

struct Server {
    database: Arc<Database>,
    tools: Vec<Tool>,
    repository: Option<Arc<str>>,
    instructions: String,
    admitted: Arc<Semaphore>,
    active: Arc<Semaphore>,
    readers: Arc<Semaphore>,
    writer: Arc<Semaphore>,
}

impl Server {
    fn new(config: StoreConfig, options: &ServeOptions) -> Self {
        Self {
            database: Arc::new(Database {
                config,
                initialized: Mutex::new(false),
            }),
            tools: catalog::tools(options.profile_only),
            repository: options.repository.as_deref().map(Arc::from),
            instructions: catalog::instructions(
                options.repository.as_deref(),
                options.profile_only,
            ),
            admitted: Arc::new(Semaphore::new(32)),
            active: Arc::new(Semaphore::new(16)),
            readers: Arc::new(Semaphore::new(4)),
            writer: Arc::new(Semaphore::new(1)),
        }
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
        let active = self
            .active
            .clone()
            .acquire_owned()
            .await
            .expect("open semaphore");
        // wake and recall also publish best-effort read counts.
        let read = tool.annotations.as_ref().and_then(|a| a.read_only_hint) == Some(true)
            && !matches!(tool.name.as_ref(), "wake" | "recall");
        let lane = if read { &self.readers } else { &self.writer };
        let connection = lane.clone().acquire_owned().await.expect("open semaphore");
        let database = self.database.clone();
        let repository = self.repository.clone();
        let cancel = ctx.ct.child_token();
        let guard = cancel.clone().drop_guard();
        let value = tokio::task::spawn_blocking(move || {
            // Keep the permits until SQLite has closed, even if the awaiting future was cancelled.
            let _permits = (admitted, active, connection);
            if cancel.is_cancelled() {
                return Err(StoreError::deadline_exceeded("request cancelled"));
            }
            let arguments = request.arguments.unwrap_or_default();
            dispatch::execute(&tool, arguments, repository.as_deref(), || {
                let mut store = database.open(read)?;
                let progress = cancel.clone();
                store
                    .raw_conn_mut()
                    .progress_handler(256, Some(move || progress.is_cancelled()))?;
                store
                    .raw_conn_mut()
                    .commit_hook(Some(move || cancel.is_cancelled()))?;
                Ok(store)
            })
        })
        .await
        .map_err(|err| StoreError::internal(err.to_string()))?;
        guard.disarm();
        value
    }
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
        ServerConfig::new(ServerCapabilities::builder().enable_tools().build())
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
            return Ok(CallToolResult::error(vec![ContentBlock::text(format!(
                "Unknown tool: {name}"
            ))])
            .into());
        };
        let value = tokio::select! {
            _ = context.ct.cancelled() => Err(StoreError::deadline_exceeded("request cancelled")),
            value = tokio::time::timeout(deadline, self.execute(tool.clone(),request,&context)) =>
                value.unwrap_or_else(|_| Err(StoreError::deadline_exceeded("request deadline exceeded"))),
        };
        let result = match value {
            Ok(value) => {
                let content =
                    ContentBlock::text(serde_json::to_string_pretty(&value).expect("JSON value"));
                let mut result = CallToolResult::success(vec![content]);
                result.structured_content = Some(value);
                result
            }
            Err(error) => CallToolResult::error(vec![ContentBlock::text(format!(
                "Error executing tool {name}: {error}"
            ))]),
        };
        Ok(result.into())
    }
}

pub async fn serve(
    mut config: StoreConfig,
    options: ServeOptions,
) -> Result<(), Box<dyn std::error::Error>> {
    let max_frame_bytes = options.max_frame_bytes;
    if config.path == std::path::Path::new(":memory:") {
        // The stdio oracle resolves --db as a filename, including this literal.
        config.path = std::path::absolute(config.path)?;
    }
    let (stdin, stdout) = rmcp::transport::stdio();
    let (input, rejected) = input::Input::new(stdin, max_frame_bytes);
    let (output, failure) = output::Output::new(stdout);
    let session = async move {
        let service = Server::new(config, &options).serve((input, output)).await?;
        if let QuitReason::JoinError(error) = service.waiting().await? {
            return Err(error.into());
        }
        Ok(())
    };
    let result = tokio::select! {
        // Dropping the SDK transport normally also drops the sender.
        Ok(kind) = failure => Err(std::io::Error::from(kind).into()),
        result = session => result,
    };
    if let Some(rejection) = rejected.get() {
        return Err(rejection.to_string().into());
    }
    result
}
