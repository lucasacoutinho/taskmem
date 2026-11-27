//! Private protocol for instrumented executables. The selector alone grants no
//! control. On POSIX the parent passes a private anonymous socketpair through
//! stderr, leaving stdin/stdout available for application data. On Windows
//! the CLI driver dedicates separate inherited input and error pipes to control.
use serde::Deserialize;
use serde_json::{Value, json};
use std::{
    collections::BTreeSet,
    io::{self, BufRead, Read, Write},
    sync::{Mutex, OnceLock},
};

const POINTS: &[&str] = &[
    "sql_before_commit",
    "sql_after_commit",
    "arena_before_write",
    "arena_torn_write",
    "arena_before_sync",
    "arena_after_sync",
    "index_before_rename",
    "index_after_rename",
    "skill_before_publish",
    "skill_after_publish",
    "arena_repair_write",
    "arena_repair_sync",
    "arena_successor_write",
    "arena_successor_sync",
    "sql_writer_attempt",
    "sql_writer_acquired",
    "sql_writer_released",
    "arena_lock_attempt",
    "arena_lock_acquired",
    "arena_lock_released",
    "snapshot_barrier",
];

#[derive(Clone, Copy, Default, Deserialize, PartialEq)]
#[serde(rename_all = "snake_case")]
enum Action {
    #[default]
    Continue,
    Terminate,
    #[serde(rename = "fail(EIO)")]
    Error,
    ZeroProgress,
    Prefix(usize),
    Omit,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Rule {
    point: String,
    occurrence: Option<usize>,
    #[serde(default)]
    action: Action,
    snapshot: Option<Snapshot>,
    #[serde(skip)]
    seen: usize,
}

#[derive(Deserialize, PartialEq)]
#[serde(deny_unknown_fields)]
struct Snapshot {
    operation: String,
    kind: String,
    object: String,
    edge: String,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Plan {
    actor: String,
    rules: Vec<Rule>,
    mutation: Option<Mutation>,
}

#[derive(Clone, Copy, Deserialize, PartialEq)]
#[serde(rename_all = "snake_case")]
pub(crate) enum Mutation {
    InvertLocks,
    SkipProtection,
}

struct Control {
    plan: Plan,
    input: Box<dyn BufRead + Send>,
    output: Box<dyn Write + Send>,
}
static CONTROL: OnceLock<Mutex<Control>> = OnceLock::new();

fn invalid() -> io::Error {
    io::Error::new(io::ErrorKind::InvalidInput, "invalid recovery control")
}

fn line(input: &mut dyn BufRead) -> io::Result<String> {
    let mut s = String::new();
    input.take(16_384).read_line(&mut s)?;
    s.strip_suffix('\n').map(str::to_owned).ok_or_else(invalid)
}

type Pipes = (Box<dyn BufRead + Send>, Box<dyn Write + Send>);
fn inherited_channel() -> io::Result<Pipes> {
    #[cfg(unix)]
    {
        use std::os::{fd::AsFd, unix::net::UnixStream};
        let socket = UnixStream::from(io::stderr().as_fd().try_clone_to_owned()?);
        if !socket.peer_addr()?.is_unnamed() || !socket.local_addr()?.is_unnamed() {
            return Err(invalid());
        }
        Ok((
            Box::new(io::BufReader::new(socket.try_clone()?)),
            Box::new(socket),
        ))
    }
    #[cfg(windows)]
    {
        use std::os::windows::io::AsRawHandle;
        use windows_sys::Win32::Storage::FileSystem::{FILE_TYPE_PIPE, GetFileType};
        for h in [io::stdin().as_raw_handle(), io::stderr().as_raw_handle()] {
            // SAFETY: both standard streams remain open for this handle query.
            if unsafe { GetFileType(h) } != FILE_TYPE_PIPE {
                return Err(invalid());
            }
        }
        Ok((
            Box::new(io::BufReader::new(io::stdin())),
            Box::new(io::stderr()),
        ))
    }
}

impl Rule {
    fn valid(&self) -> bool {
        let p = self.point.as_str();
        let write = matches!(p, "arena_repair_write" | "arena_successor_write");
        let phase_io = write || matches!(p, "arena_repair_sync" | "arena_successor_sync");
        let before = self.snapshot.as_ref().is_some_and(|s| s.edge == "before");
        let valid_snapshot = self.snapshot.as_ref().is_none_or(|s| {
            p == "snapshot_barrier"
                && matches!(s.operation.as_str(), "backup" | "restore")
                && match s.kind.as_str() {
                    "file" => {
                        s.object == "taskmem.sqlite3"
                            || s.object
                                .strip_prefix("taskmem.sqlite3.sidecars/")
                                .and_then(|name| name.strip_suffix(".tmreg"))
                                .is_some_and(|stem| {
                                    stem.len() == 16
                                        && stem.bytes().all(|c| {
                                            c.is_ascii_hexdigit() && !c.is_ascii_uppercase()
                                        })
                                })
                    }
                    "nested_directory" => s.object == "taskmem.sqlite3.sidecars",
                    "staging_root" | "publish" | "published_root" => s.object == ".",
                    "manifest_file" => s.operation == "backup" && s.object == "manifest.json",
                    "destination_parent" => s.object == "..",
                    _ => false,
                }
                && matches!(s.edge.as_str(), "before" | "after")
        });
        POINTS.contains(&p)
            && valid_snapshot
            && self.occurrence != Some(0)
            && match self.action {
                Action::Continue | Action::Terminate => true,
                Action::Prefix(n) => (write || p == "arena_torn_write") && (1..=64).contains(&n),
                Action::Error => phase_io || before,
                Action::ZeroProgress => write,
                Action::Omit => {
                    before && self.snapshot.as_ref().is_some_and(|s| s.kind != "publish")
                }
            }
    }
}

pub(crate) fn arm() -> io::Result<()> {
    let Some(selected) = std::env::var_os("TASKMEM_TEST_FAILPOINT") else {
        return Ok(());
    };
    let selected: BTreeSet<_> = selected.to_str().ok_or_else(invalid)?.split(',').collect();
    if !selected.iter().all(|p| POINTS.contains(p)) {
        return Err(invalid());
    }
    let (mut input, output) = inherited_channel()?;
    let plan: Plan = serde_json::from_str(&line(&mut input)?).map_err(|_| invalid())?;
    if plan.actor.is_empty()
        || !plan.rules.iter().all(Rule::valid)
        || selected != plan.rules.iter().map(|r| r.point.as_str()).collect()
    {
        return Err(invalid());
    }
    CONTROL
        .set(Mutex::new(Control {
            plan,
            input,
            output,
        }))
        .map_err(|_| invalid())
}

pub(crate) fn mutation(m: Mutation) -> bool {
    CONTROL
        .get()
        .is_some_and(|p| p.lock().is_ok_and(|p| p.plan.mutation == Some(m)))
}

fn barrier(input: &mut dyn BufRead, output: &mut dyn Write, message: Value) -> io::Result<()> {
    writeln!(output, "{message}")?;
    match line(input)?.as_str() {
        "continue" => Ok(()),
        "terminate" => std::process::exit(86),
        _ => Err(invalid()),
    }
}

fn hit(point: &str, detail: Value, snapshot: Option<&Snapshot>) -> io::Result<Action> {
    let Some(plan) = CONTROL.get() else {
        return Ok(Action::Continue);
    };
    let mut control = plan.lock().map_err(|_| invalid())?;
    let Control {
        plan: Plan { actor, rules, .. },
        input,
        output,
    } = &mut *control;
    let matches =
        |r: &Rule| r.point == point && (r.snapshot.is_none() || r.snapshot.as_ref() == snapshot);
    for r in rules.iter_mut().filter(|r| matches(r)) {
        r.seen += 1;
    }
    for r in rules.iter().filter(|r| matches(r)) {
        if r.occurrence.is_some_and(|i| i != r.seen) {
            continue;
        }
        barrier(
            input,
            output,
            json!({"actor":actor,"point":point,"occurrence":r.seen,"detail":detail}),
        )?;
        match r.action {
            Action::Error => {
                #[cfg(unix)]
                return Err(rustix::io::Errno::IO.into());
                #[cfg(windows)]
                return Err(io::Error::other("injected I/O device error"));
            }
            Action::Terminate => std::process::exit(86),
            Action::Continue => (),
            a => return Ok(a),
        }
    }
    Ok(Action::Continue)
}

pub(crate) fn stop(point: &str) -> io::Result<()> {
    hit(point, Value::Null, None).map(drop)
}

// Drop callbacks run after the lock-owning field has dropped. A broken control
// channel must terminate this test child before it can issue another receipt.
pub(crate) fn lock(point: &str, identity: &Value) -> io::Result<()> {
    hit(point, identity.clone(), None).map(drop)
}
pub(crate) struct Released(pub &'static str, pub Value);
impl Drop for Released {
    fn drop(&mut self) {
        if lock(self.0, &self.1).is_err() {
            std::process::exit(87);
        }
    }
}

pub(crate) fn write_limit(point: &str, offset: u64, len: usize) -> io::Result<(usize, bool)> {
    match hit(point, json!({"offset":offset,"remaining":len}), None)? {
        Action::ZeroProgress => Ok((0, false)),
        Action::Prefix(n) if n <= len => Ok((n, true)),
        Action::Prefix(_) => Err(invalid()),
        _ => Ok((len, false)),
    }
}

pub(crate) fn wrote(point: &str, offset: u64, bytes: usize) -> io::Result<()> {
    let mut control = CONTROL
        .get()
        .ok_or_else(invalid)?
        .lock()
        .map_err(|_| invalid())?;
    let Control {
        plan,
        input,
        output,
    } = &mut *control;
    barrier(
        input,
        output,
        json!({"actor":plan.actor,"point":point,"detail":{"offset":offset,"written":bytes}}),
    )
}

pub(crate) fn snapshot(operation: &str, kind: &str, object: &str, edge: &str) -> io::Result<bool> {
    let s = Snapshot {
        operation: operation.into(),
        kind: kind.into(),
        object: object.into(),
        edge: edge.into(),
    };
    let detail = json!({"operation":operation,"kind":kind,"object":object,"edge":edge});
    Ok(hit("snapshot_barrier", detail, Some(&s))? != Action::Omit)
}
