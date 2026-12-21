//! Command routing of `taskmem-harness`, in the order the Python 0.3 harness checks its arguments.
//!
//! Each verb maps a library result or failure to its wire format: a JSON line on stdout, or a
//! message on stderr with exit status 1.

use crate::{
    domain::StoreResult,
    harness::{
        attached::{self, ReaderConfig},
        hooks::{self, OWNER, Paths, namespace, repository_settings},
        install,
        json::Node,
        profile::{self, Source, TurnRequest, is_py_space},
    },
    service::{OpenMode, Store, StoreConfig},
};
use std::{
    ffi::OsString,
    io::{IsTerminal, Read, Write},
    path::{Path, PathBuf},
    process::ExitCode,
};

const HOOK_USAGE: &str = "Expected mcp, profile, remember, usage, lcode-replies or a hook's host name with its event on stdin";

/// A failure printed to stderr before exit status 1.
struct Exit(String);

impl<E: std::fmt::Display> From<E> for Exit {
    fn from(e: E) -> Self {
        Self(e.to_string())
    }
}

type Outcome = Result<(), Exit>;

fn exit(message: &str) -> Outcome {
    Err(Exit(message.to_owned()))
}

/// Run `taskmem-harness` with the process arguments and return its exit status.
pub fn main_entry() -> ExitCode {
    let args: Vec<OsString> = std::env::args_os().skip(1).collect();
    match route(&args) {
        Ok(()) => ExitCode::SUCCESS,
        Err(Exit(message)) => {
            eprintln!("{message}");
            ExitCode::FAILURE
        }
    }
}

fn checked_root(paths: &Paths, workspace: &Path) -> Result<Option<PathBuf>, Exit> {
    let root = attached::git_root(workspace);
    if !paths.allow_tmp
        && (attached::temporary_workspace(workspace)
            || root.as_deref().is_some_and(attached::temporary_workspace))
    {
        return Err(Exit(
            "Temporary workspace: set TASKMEM_DB or TASKMEM_ALLOW_TMP=1 to use the harness here."
                .into(),
        ));
    }
    Ok(root)
}

fn cwd_root(paths: &Paths) -> Result<Option<PathBuf>, Exit> {
    if let Some(workspace) = std::env::var_os("TASKMEM_WORKSPACE").filter(|v| !v.is_empty()) {
        return checked_root(paths, Path::new(&workspace));
    }
    checked_root(paths, &std::env::current_dir()?)
}

fn parse_mcp_args(raw: &[OsString]) -> Result<(crate::mcp::ToolSelection, Option<PathBuf>), Exit> {
    let mut tools = None;
    let mut workspace = None;
    let mut i = 0;
    while i < raw.len() {
        match raw[i].to_str() {
            Some("--tools") if i + 1 < raw.len() && tools.is_none() => {
                let mode = raw[i + 1]
                    .to_str()
                    .ok_or_else(|| Exit("invalid --tools value".into()))?;
                tools = Some(crate::mcp::ToolSelection::parse(mode)?);
                i += 2;
            }
            Some("--workspace") if i + 1 < raw.len() && workspace.is_none() => {
                if raw[i + 1].is_empty() {
                    return Err(Exit(
                        "usage: taskmem-harness mcp [--tools core|full[,coordination]] [--workspace PATH]"
                            .into(),
                    ));
                }
                workspace = Some(PathBuf::from(&raw[i + 1]));
                i += 2;
            }
            _ => {
                return Err(Exit(
                    "usage: taskmem-harness mcp [--tools core|full[,coordination]] [--workspace PATH]"
                        .into(),
                ));
            }
        }
    }
    Ok((tools.unwrap_or_default(), workspace))
}

fn reader_config(paths: &Paths) -> ReaderConfig {
    let mut config = ReaderConfig::from_env();
    config.allow_tmp = paths.allow_tmp;
    config
}

fn route(raw: &[OsString]) -> Outcome {
    let args: Vec<&str> = raw
        .iter()
        .map(|a| a.to_str().unwrap_or("\u{fffd}"))
        .collect();
    let paths = Paths::from_env()?;
    match args.as_slice() {
        [verb, ..] if ["recall", "wake", "read-task-source", "task-status"].contains(verb) => {
            forward(&paths, raw)
        }
        ["attach-lcode", thread, "--retrieval", mode] => attach(&paths, thread, Some(mode)),
        ["attach-lcode", thread] => attach(&paths, thread, None),
        ["detach-lcode", thread] => detach(&paths, thread),
        ["profile"] => terminal_profile(&paths, false),
        ["remember"] => terminal_profile(&paths, true),
        ["usage"] => usage(&paths),
        ["lcode-replies"] => lcode_replies(&paths, None),
        ["lcode-replies", "off"] => lcode_replies_off(&paths),
        ["lcode-replies", _] => lcode_replies(&paths, Some(Path::new(&raw[1]))),
        ["mcp", rest @ ..] => {
            let _ = rest;
            let (tools, workspace) = parse_mcp_args(&raw[1..])?;
            mcp(&paths, tools, workspace.as_deref())
        }
        [verb, rest @ ..] if *verb == "install" || *verb == "uninstall" => {
            let report = install::run(*verb == "install", rest, &paths.home)?;
            println!("{}", report.pretty());
            Ok(())
        }
        _ => hook(&paths, &args),
    }
}

/// Run a read verb of the `taskmem` CLI next to this executable in this repository's namespace.
fn forward(paths: &Paths, args: &[OsString]) -> Outcome {
    let Some(root) = cwd_root(paths)? else {
        return exit("Open a Git checkout to select its evidence namespace.");
    };
    let exe = std::env::current_exe()?;
    let cli = exe.with_file_name(format!("taskmem{}", std::env::consts::EXE_SUFFIX));
    let mut command = std::process::Command::new(cli);
    command
        .arg("--db")
        .arg(&paths.db)
        .args(["--namespace", &namespace(&root), "--profile-owner", OWNER])
        .args(args);
    #[cfg(unix)]
    {
        let error = std::os::unix::process::CommandExt::exec(&mut command);
        Err(Exit(format!(
            "taskmem-harness: could not run taskmem: {error}"
        )))
    }
    #[cfg(not(unix))]
    {
        let status = command.status()?;
        match status.code() {
            Some(0) => Ok(()),
            _ => Err(Exit(String::new())),
        }
    }
}

fn attach(paths: &Paths, thread: &str, granularity: Option<&str>) -> Outcome {
    let Some(root) = cwd_root(paths)? else {
        return exit("Open the thread's Git checkout first.");
    };
    let mut store = paths.open(&namespace(&root), None)?;
    let ns = store.namespace().to_owned();
    let result = attached::attach_lcode(
        store.raw_conn_mut(),
        &ns,
        &root,
        thread,
        granularity,
        &reader_config(paths),
    )?;
    let order = ["thread_id", "repository", "granularity"];
    println!("{}", Node::ordered(&result, &order).dumps(true));
    Ok(())
}

fn detach(paths: &Paths, thread: &str) -> Outcome {
    let Some(root) = cwd_root(paths)? else {
        return exit("Open the thread's Git checkout first.");
    };
    let store = paths.open(&namespace(&root), None)?;
    let result = attached::detach_lcode(store.raw_conn(), store.namespace(), thread)?;
    println!(
        "{}",
        Node::ordered(&result, &["thread_id", "detached"]).dumps(true)
    );
    Ok(())
}

/// A random UUID version 4 in its hyphenated form.
fn uuid4() -> String {
    use std::hash::{BuildHasher, RandomState};
    let time = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map_or(0, |d| d.as_nanos());
    let hi = RandomState::new().hash_one((time, std::process::id()));
    let lo = RandomState::new().hash_one((time, hi));
    let hi = (hi & !0xf000) | 0x4000;
    let lo = (lo & !(0b11 << 62)) | (0b10 << 62);
    format!(
        "{:08x}-{:04x}-{:04x}-{:04x}-{:012x}",
        hi >> 32,
        (hi >> 16) & 0xffff,
        hi & 0xffff,
        lo >> 48,
        lo & 0xffff_ffff_ffff
    )
}

fn terminal_profile(paths: &Paths, remember: bool) -> Outcome {
    let Some(root) = cwd_root(paths)? else {
        return exit("Open a Git checkout to select a repository.");
    };
    let (repo, known) = repository_settings(&paths.home, Some(&root))?;
    let repo = repo.unwrap_or_default();
    let mut store = paths.open(&namespace(&root), Some(OWNER))?;
    let owner = store.profile_owner().to_owned();
    if !remember {
        let view = profile::profile(store.raw_conn(), &owner, &repo)?;
        println!("{}", Node::from(&view).pretty());
        return Ok(());
    }
    if !std::io::stdin().is_terminal() {
        return exit("Type the instruction in an interactive terminal.");
    }
    let conversation = format!("terminal/{}", uuid4());
    let mut question = format!("TaskMem ({repo}) > ");
    loop {
        print!("{question}");
        std::io::stdout().flush()?;
        let mut line = String::new();
        if std::io::stdin().read_line(&mut line)? == 0 {
            return Ok(());
        }
        let text = line.trim_matches(is_py_space);
        if text.is_empty() {
            return Ok(());
        }
        let request = TurnRequest {
            known: known.clone(),
            ignore_unrecognized: true,
            ..TurnRequest::new(repo.clone(), text, Source::Direct)
        };
        let result = profile::interpret_turn(
            store.raw_conn_mut(),
            &owner,
            &conversation,
            &uuid4(),
            &request,
        )?;
        if result["decision"]["kind"] != "choose_scope" {
            let order = ["duplicate", "decision", "profile"];
            println!("{}", Node::ordered(&result, &order).pretty());
            return Ok(());
        }
        question = format!(
            "{} ",
            result["decision"]["question"].as_str().unwrap_or_default()
        );
    }
}

fn usage(paths: &Paths) -> Outcome {
    let db = std::path::absolute(&paths.db)?;
    if !db.is_file() {
        return exit(&format!(
            "No TaskMem database at {}; initialize it first",
            db.display()
        ));
    }
    let mut config = StoreConfig::new(&db, "unbound");
    config.mode = if cwd_root(paths).is_ok() {
        OpenMode::ReadWriteExisting
    } else {
        OpenMode::ReadOnlyExisting
    };
    let report = Store::open(config)?.usage()?;
    let aliases = hooks::repository_aliases(&paths.home)?;
    let names: Vec<(String, &str)> = aliases
        .iter()
        .filter_map(|(root, alias)| Some((namespace(Path::new(root)), alias.as_str()?)))
        .collect();
    let scopes = report["namespaces"].as_array().cloned().unwrap_or_default();
    let scopes = scopes
        .iter()
        .map(|scope| {
            let ns = scope["namespace"].as_str().unwrap_or_default();
            let mut node = Node::ordered(
                scope,
                &[
                    "namespace",
                    "repository",
                    "sources",
                    "auto_sources",
                    "last_write_at",
                    "reads",
                ],
            );
            let known = scope["repository"].as_str().filter(|r| !r.is_empty());
            if known.is_none() {
                let alias = names.iter().find(|(n, _)| n == ns).map(|(_, a)| *a);
                node.set("repository", alias.map_or(Node::Null, Node::str));
            }
            let reads = ["total", "with_results", "empty", "last_read_at"];
            node.set("reads", Node::ordered(&scope["reads"], &reads));
            node
        })
        .collect();
    let mut out = Node::ordered(&report, &["namespaces", "counted"]);
    out.set("namespaces", Node::Array(scopes));
    println!("{}", out.pretty());
    Ok(())
}

fn lcode_replies(paths: &Paths, path: Option<&Path>) -> Outcome {
    let root = match path {
        Some(p) => checked_root(paths, p)?,
        None => cwd_root(paths)?,
    };
    let Some(root) = root else {
        return exit(
            "Open a Git checkout, or name one by its absolute path, to select its lcode threads.",
        );
    };
    let ns = namespace(&root);
    let mut store = paths.open(&ns, Some(OWNER))?;
    let mut writer = paths.open(&ns, Some(OWNER))?;
    let now_ms = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map_or(0, |d| i64::try_from(d.as_millis()).unwrap_or(i64::MAX));
    let mut save = |thread: &str, item: &str, text: &str| -> StoreResult<bool> {
        let saved = hooks::save_reply(
            &mut writer,
            "an lcode thread",
            "lcode",
            thread,
            item,
            text,
            false,
        )?;
        Ok(saved["duplicate"] != true)
    };
    let result = attached::lcode_replies(
        store.raw_conn_mut(),
        &ns,
        &root,
        now_ms,
        &reader_config(paths),
        &mut save,
    )?;
    let order = [
        "saved",
        "changed_threads",
        "unreadable",
        "skipped",
        "detail",
    ];
    println!("{}", Node::ordered(&result, &order).dumps(true));
    Ok(())
}

fn lcode_replies_off(paths: &Paths) -> Outcome {
    let Some(root) = cwd_root(paths)? else {
        return exit(
            "Open a Git checkout, or name one by its absolute path, to select its lcode threads.",
        );
    };
    let store = paths.open(&namespace(&root), Some(OWNER))?;
    store.raw_conn().execute(
        "DELETE FROM lcode_replies WHERE namespace_id=(SELECT id FROM namespaces WHERE name=?)",
        [store.namespace()],
    )?;
    println!("{{\"lcode_replies\": \"off\"}}");
    Ok(())
}

/// Outside a Git checkout the server offers only `profile`, in the "unbound" namespace.
fn mcp(paths: &Paths, tools: crate::mcp::ToolSelection, workspace: Option<&Path>) -> Outcome {
    let root = match workspace {
        Some(path) => checked_root(paths, path)?,
        None => cwd_root(paths)?,
    };
    let (repository, _) = repository_settings(&paths.home, root.as_deref())?;
    if let Some(root) = &root {
        hooks::refresh_lcode_replies(root, paths);
    }
    let ns = root
        .as_deref()
        .map_or_else(|| "unbound".to_owned(), namespace);
    let mut config = StoreConfig::new(&paths.db, ns);
    config.profile_owner = Some(OWNER.to_owned());
    let options = crate::mcp::ServeOptions {
        tools: tools.mode,
        coordination: tools.coordination,
        repository,
        profile_only: root.is_none(),
        ..Default::default()
    };
    let runtime = tokio::runtime::Builder::new_current_thread()
        .enable_all()
        .build()?;
    let result = runtime.block_on(crate::mcp::serve(config, options));
    // Tokio stdio can have a blocking read outstanding after a transport failure.
    runtime.shutdown_background();
    result.map_err(|e| Exit(format!("taskmem-harness: {e}")))
}

fn host_name(arg: &str) -> bool {
    let mut chars = arg.chars();
    chars.next().is_some_and(|c| c.is_ascii_lowercase())
        && arg.len() <= 32
        && chars.all(|c| c.is_ascii_lowercase() || c.is_ascii_digit() || c == '-')
}

fn hook(paths: &Paths, args: &[&str]) -> Outcome {
    let [host] = args else {
        return exit(HOOK_USAGE);
    };
    if !host_name(host) || std::io::stdin().is_terminal() {
        return exit(HOOK_USAGE);
    }
    let mut input = Vec::new();
    std::io::stdin()
        .lock()
        .take(hooks::MAX_EVENT_BYTES as u64 + 1)
        .read_to_end(&mut input)?;
    let out = hooks::hook(host, &input, paths);
    std::io::stderr().write_all(out.stderr.as_bytes())?;
    std::io::stdout().write_all(out.stdout.as_bytes())?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn uuid4_has_the_version_and_variant() {
        let id = uuid4();
        assert_eq!(id.len(), 36);
        assert_eq!(&id[14..15], "4");
        assert!("89ab".contains(&id[19..20]));
        assert_ne!(id, uuid4());
    }

    #[test]
    fn host_names_follow_the_python_pattern() {
        assert!(host_name("claude"));
        assert!(host_name("a-1"));
        assert!(!host_name("1a"));
        assert!(!host_name("Claude"));
        assert!(!host_name(&"a".repeat(33)));
        assert!(host_name(&"a".repeat(32)));
    }
}
