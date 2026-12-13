use std::io;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ErrorClass {
    Invalid,
    Json,
    Schema,
    NotFound,
    Conflict,
    StaleRevision,
    Busy,
    DeadlineExceeded,
    UnsupportedArena,
    Record,
    Database,
    Io,
    Internal,
}

impl ErrorClass {
    pub fn category(self) -> &'static str {
        match self {
            Self::Invalid => "invalid",
            Self::Json => "json",
            Self::Schema => "schema",
            Self::NotFound => "not_found",
            Self::Conflict => "conflict",
            Self::StaleRevision => "stale_revision",
            Self::Busy => "busy",
            Self::DeadlineExceeded => "deadline_exceeded",
            Self::UnsupportedArena => "unsupported_arena",
            Self::Record => "record",
            Self::Database => "database",
            Self::Io => "io",
            Self::Internal => "internal",
        }
    }

    pub fn cli_exit_code(self) -> i32 {
        match self {
            Self::Invalid
            | Self::Json
            | Self::Schema
            | Self::Conflict
            | Self::StaleRevision
            | Self::Record
            | Self::UnsupportedArena => 2,
            Self::NotFound
            | Self::Busy
            | Self::DeadlineExceeded
            | Self::Database
            | Self::Io
            | Self::Internal => 1,
        }
    }
}

#[derive(Debug, Clone, thiserror::Error)]
#[error("{message}")]
pub struct StoreError {
    pub class: ErrorClass,
    pub cli_type: &'static str,
    pub message: String,
    pub unknown_outcome: bool,
    /// Structured state that explains a typed failure, such as the current fact in a conflict.
    pub detail: Option<Box<serde_json::Value>>,
}

impl StoreError {
    pub fn new(class: ErrorClass, cli_type: &'static str, message: impl Into<String>) -> Self {
        Self {
            class,
            cli_type,
            message: message.into(),
            unknown_outcome: false,
            detail: None,
        }
    }

    /// Attaches structured detail. The message stays free of stored content.
    pub fn with_detail(mut self, detail: serde_json::Value) -> Self {
        self.detail = Some(Box::new(detail));
        self
    }

    pub fn invalid(msg: impl Into<String>) -> Self {
        Self::new(ErrorClass::Invalid, "ValueError", msg)
    }

    pub fn json(msg: impl Into<String>) -> Self {
        Self::new(ErrorClass::Json, "JSONDecodeError", msg)
    }

    pub fn schema(msg: impl Into<String>) -> Self {
        Self::new(ErrorClass::Schema, "ValueError", msg)
    }

    pub fn not_found(msg: impl Into<String>) -> Self {
        Self::new(ErrorClass::NotFound, "FileNotFoundError", msg)
    }

    pub fn conflict(msg: impl Into<String>) -> Self {
        Self::new(ErrorClass::Conflict, "ValueError", msg)
    }

    pub fn stale_revision(msg: impl Into<String>) -> Self {
        Self::new(ErrorClass::StaleRevision, "ValueError", msg)
    }

    pub fn busy(msg: impl Into<String>) -> Self {
        Self::new(ErrorClass::Busy, "OperationalError", msg)
    }

    pub fn deadline_exceeded(msg: impl Into<String>) -> Self {
        Self::new(ErrorClass::DeadlineExceeded, "TimeoutError", msg)
    }

    pub fn unsupported_arena(msg: impl Into<String>) -> Self {
        Self::new(ErrorClass::UnsupportedArena, "RuntimeError", msg)
    }

    pub fn record(msg: impl Into<String>) -> Self {
        Self::new(ErrorClass::Record, "ValueError", msg)
    }

    pub fn database(cli_type: &'static str, msg: impl Into<String>) -> Self {
        Self::new(ErrorClass::Database, cli_type, msg)
    }

    pub fn io_error(err: io::Error) -> Self {
        let cli_type = match err.kind() {
            io::ErrorKind::NotFound => "FileNotFoundError",
            io::ErrorKind::AlreadyExists => "FileExistsError",
            io::ErrorKind::PermissionDenied => "PermissionError",
            io::ErrorKind::IsADirectory => "IsADirectoryError",
            io::ErrorKind::NotADirectory => "NotADirectoryError",
            io::ErrorKind::BrokenPipe => "BrokenPipeError",
            io::ErrorKind::TimedOut => "TimeoutError",
            _ => "OSError",
        };
        let class = match err.kind() {
            io::ErrorKind::NotFound => ErrorClass::NotFound,
            _ => ErrorClass::Io,
        };
        Self::new(class, cli_type, err.to_string())
    }

    pub fn internal(msg: impl Into<String>) -> Self {
        Self::new(ErrorClass::Internal, "RuntimeError", msg)
    }

    pub fn with_unknown_outcome(mut self) -> Self {
        self.unknown_outcome = true;
        if !self.message.starts_with("publication outcome unknown") {
            self.message = format!("publication outcome unknown: {}", self.message);
        }
        self
    }

    pub fn exit_code(&self) -> i32 {
        self.class.cli_exit_code()
    }
}

impl From<io::Error> for StoreError {
    fn from(err: io::Error) -> Self {
        Self::io_error(err)
    }
}

impl From<rusqlite::Error> for StoreError {
    fn from(err: rusqlite::Error) -> Self {
        match &err {
            rusqlite::Error::SqliteFailure(ffi_err, _) => {
                use rusqlite::ErrorCode;
                match ffi_err.code {
                    ErrorCode::DatabaseBusy | ErrorCode::DatabaseLocked => {
                        Self::busy(err.to_string())
                    }
                    ErrorCode::ConstraintViolation => {
                        Self::database("IntegrityError", err.to_string())
                    }
                    ErrorCode::ReadOnly
                    | ErrorCode::DiskFull
                    | ErrorCode::SystemIoFailure
                    | ErrorCode::CannotOpen => Self::database("OperationalError", err.to_string()),
                    ErrorCode::DatabaseCorrupt | ErrorCode::NotADatabase => {
                        Self::database("DatabaseError", err.to_string())
                    }
                    _ => Self::database("OperationalError", err.to_string()),
                }
            }
            _ => Self::database("DatabaseError", err.to_string()),
        }
    }
}

impl From<serde_json::Error> for StoreError {
    fn from(err: serde_json::Error) -> Self {
        Self::json(err.to_string())
    }
}

pub type StoreResult<T> = Result<T, StoreError>;
