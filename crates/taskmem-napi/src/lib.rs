mod dispatch;
mod error;

use napi::{Env, Task, bindgen_prelude::AsyncTask};
use napi_derive::napi;
use std::sync::{Arc, Mutex};
use taskmem::service::Store;

/// Thread-safe handle to an in-process TaskMem [`Store`]. Every I/O operation runs on the
/// libuv worker pool so the JavaScript event loop is never blocked.
#[napi]
pub struct NativeStore {
    inner: Arc<Mutex<Option<Store>>>,
    namespace: String,
    profile_owner: String,
    db_path: Option<String>,
}

pub struct OpenStoreTask {
    options_json: String,
}

impl Task for OpenStoreTask {
    type Output = NativeStore;
    type JsValue = NativeStore;

    fn compute(&mut self) -> napi::Result<Self::Output> {
        let config =
            dispatch::parse_open_options(&self.options_json).map_err(error::encode_store_error)?;
        let store = Store::open(config).map_err(error::encode_store_error)?;
        let namespace = store.namespace().to_owned();
        let profile_owner = store.profile_owner().to_owned();
        let db_path = store.path().map(|p| p.to_string_lossy().into_owned());
        Ok(NativeStore {
            inner: Arc::new(Mutex::new(Some(store))),
            namespace,
            profile_owner,
            db_path,
        })
    }

    fn resolve(&mut self, _env: Env, output: Self::Output) -> napi::Result<Self::JsValue> {
        Ok(output)
    }
}

pub struct StoreCallTask {
    inner: Arc<Mutex<Option<Store>>>,
    op: String,
    params_json: String,
}

impl Task for StoreCallTask {
    type Output = String;
    type JsValue = String;

    fn compute(&mut self) -> napi::Result<Self::Output> {
        let mut guard = self
            .inner
            .lock()
            .map_err(|_| error::internal_error("store mutex poisoned"))?;
        let store = guard.as_mut().ok_or_else(error::closed_error)?;
        let value = dispatch::dispatch_store(store, &self.op, &self.params_json)
            .map_err(error::encode_store_error)?;
        serde_json::to_string(&value)
            .map_err(|e| error::internal_error(format!("failed to serialize result: {e}")))
    }

    fn resolve(&mut self, _env: Env, output: Self::Output) -> napi::Result<Self::JsValue> {
        Ok(output)
    }
}

pub struct CloseStoreTask {
    inner: Arc<Mutex<Option<Store>>>,
}

impl Task for CloseStoreTask {
    type Output = ();
    type JsValue = ();

    fn compute(&mut self) -> napi::Result<Self::Output> {
        let store = {
            let mut guard = self
                .inner
                .lock()
                .map_err(|_| error::internal_error("store mutex poisoned"))?;
            guard.take()
        };
        if let Some(store) = store {
            store.close().map_err(error::encode_store_error)?;
        }
        Ok(())
    }

    fn resolve(&mut self, _env: Env, _: Self::Output) -> napi::Result<Self::JsValue> {
        Ok(())
    }
}

pub struct StaticCallTask {
    op: String,
    params_json: String,
}

impl Task for StaticCallTask {
    type Output = String;
    type JsValue = String;

    fn compute(&mut self) -> napi::Result<Self::Output> {
        let value = dispatch::dispatch_static(&self.op, &self.params_json)
            .map_err(error::encode_store_error)?;
        serde_json::to_string(&value)
            .map_err(|e| error::internal_error(format!("failed to serialize result: {e}")))
    }

    fn resolve(&mut self, _env: Env, output: Self::Output) -> napi::Result<Self::JsValue> {
        Ok(output)
    }
}

pub struct ServeMcpTask {
    options_json: String,
}

impl Task for ServeMcpTask {
    type Output = ();
    type JsValue = ();

    fn compute(&mut self) -> napi::Result<Self::Output> {
        let (config, serve_opts) = dispatch::parse_mcp_serve_params(&self.options_json)
            .map_err(error::encode_store_error)?;
        taskmem::mcp::serve_stdio_blocking(config, serve_opts)
            .map_err(error::encode_store_error)?;
        Ok(())
    }

    fn resolve(&mut self, _env: Env, _: Self::Output) -> napi::Result<Self::JsValue> {
        Ok(())
    }
}

#[napi]
impl NativeStore {
    #[napi(getter)]
    pub fn namespace(&self) -> String {
        self.namespace.clone()
    }

    #[napi(getter)]
    pub fn profile_owner(&self) -> String {
        self.profile_owner.clone()
    }

    #[napi(getter)]
    pub fn db_path(&self) -> Option<String> {
        self.db_path.clone()
    }

    #[napi(getter)]
    pub fn is_closed(&self) -> bool {
        self.inner.lock().map_or(true, |g| g.is_none())
    }

    #[napi]
    pub fn call(&self, op: String, params_json: String) -> AsyncTask<StoreCallTask> {
        AsyncTask::new(StoreCallTask {
            inner: Arc::clone(&self.inner),
            op,
            params_json,
        })
    }

    #[napi]
    pub fn close(&self) -> AsyncTask<CloseStoreTask> {
        AsyncTask::new(CloseStoreTask {
            inner: Arc::clone(&self.inner),
        })
    }
}

#[napi]
pub fn open_store(options_json: String) -> AsyncTask<OpenStoreTask> {
    AsyncTask::new(OpenStoreTask { options_json })
}

#[napi]
pub fn call_static(op: String, params_json: String) -> AsyncTask<StaticCallTask> {
    AsyncTask::new(StaticCallTask { op, params_json })
}

#[napi]
pub fn serve_mcp_stdio(options_json: String) -> AsyncTask<ServeMcpTask> {
    AsyncTask::new(ServeMcpTask { options_json })
}

#[napi]
pub fn version() -> String {
    taskmem::VERSION.to_owned()
}

#[napi]
pub fn namespace_for_root_sync(root: String) -> napi::Result<String> {
    if root.is_empty() {
        return Err(error::invalid_error("root path must not be empty"));
    }
    Ok(taskmem::harness::hooks::namespace(std::path::Path::new(
        &root,
    )))
}
