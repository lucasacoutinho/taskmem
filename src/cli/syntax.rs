//! Keep the public argparse usage and diagnostics while clap validates the arguments.
use super::args::Cli;
use clap::{
    CommandFactory, Parser,
    error::{ContextKind as C, ErrorKind as K},
};
use std::{
    ffi::OsString,
    io::{self, Write},
    process::ExitCode,
};

fn help_text() -> &'static str {
    static TEXT: std::sync::OnceLock<String> = std::sync::OnceLock::new();
    TEXT.get_or_init(|| include_str!("help.txt").replace("\r\n", "\n"))
}

fn help(name: &str) -> Option<&'static str> {
    help_text().split("@@ ").find_map(|section| {
        let (key, body) = section.split_once('\n')?;
        (key == name).then(|| {
            body.strip_suffix("\n\n")
                .map_or(body, |s| &body[..s.len() + 1])
        })
    })
}

fn command_index(argv: &[OsString]) -> Option<usize> {
    let mut args = argv.iter().enumerate().skip(1);
    while let Some((index, arg)) = args.next() {
        let s = arg.to_str().unwrap_or("");
        if matches!(s, "--help" | "-h" | "--version") {
            return None;
        }
        if ["--db", "--namespace", "--workspace", "--profile-owner"]
            .iter()
            .any(|opt| opt.starts_with(s) && s.starts_with("--") && s.len() > 2)
        {
            args.next();
        } else if !s.starts_with('-') || s == "-" {
            return Some(index);
        }
    }
    None
}

fn argument(label: &str) -> String {
    let first = label
        .split_whitespace()
        .next()
        .unwrap_or(label)
        .trim_matches(['<', '>', '[', ']']);
    if first.starts_with('-') {
        first.to_owned()
    } else {
        first.to_ascii_lowercase().replace('-', "_")
    }
}

fn error_message(scope: &str, message: &str) -> Option<String> {
    let usage = help(scope)?
        .split("\n\n")
        .next()?
        .replace(",skills,backup,restore,namespace,archive,gc}", "}");
    let prog = match scope {
        "taskmem" => scope.to_owned(),
        name => format!("taskmem {name}"),
    };
    Some(format!("{usage}\n{prog}: error: {message}\n"))
}

fn reject(scope: &str, message: &str) -> ExitCode {
    if let Some(rendered) = error_message(scope, message) {
        let _ = io::stderr().write_all(rendered.as_bytes());
    }
    ExitCode::from(2)
}

fn option_like(text: &str) -> bool {
    let Some(rest) = text.strip_prefix('-') else {
        return false;
    };
    if rest.is_empty() || text.contains(' ') {
        return false;
    }
    // argparse accepts -12 and -.5 as positional numbers, but treats -1e2 as an option.
    if let Some((whole, fraction)) = rest.split_once('.') {
        return fraction.is_empty()
            || !whole
                .chars()
                .chain(fraction.chars())
                .all(|c| super::input::decimal(c).is_some());
    }
    !rest.chars().all(|c| super::input::decimal(c).is_some())
}

fn scan_error(accepted: &[OsString], scope: &str, message: &str) -> ExitCode {
    // A value that was already consumed may have failed its typed parser first.
    if let Err(err) = Cli::try_parse_from(accepted)
        && matches!(
            err.kind(),
            K::InvalidValue | K::ValueValidation | K::ArgumentConflict
        )
        && let Some(rendered) = diagnostic(&err, scope, accepted)
    {
        let _ = io::stderr().write_all(rendered.as_bytes());
        return ExitCode::from(2);
    }
    reject(scope, message)
}

// argparse groups adjacent positionals, skips unknown options until required
// arguments have been checked, and diagnoses ambiguous long prefixes. Apply
// these rules to clap's schema before running its typed parsers.
fn scan(
    cmd: &clap::Command,
    tokens: &[OsString],
    accepted: &mut Vec<OsString>,
    extras: &mut Vec<String>,
) -> Result<(), ExitCode> {
    let required = cmd
        .get_positionals()
        .filter(|p| p.is_required_set())
        .count();
    let max = cmd
        .get_positionals()
        .map(|p| p.get_num_args().map_or(1, |n| n.max_values()))
        .fold(0usize, usize::saturating_add);
    let options: Vec<_> = cmd
        .get_arguments()
        .flat_map(|a| {
            a.get_long()
                .into_iter()
                .chain(a.get_all_aliases().unwrap_or_default())
                .map(move |name| (name, a))
        })
        .collect();
    let mut iter = tokens.iter().peekable();
    let mut seen = 0;
    let mut closed = false;
    let mut literal = false;
    while let Some(raw) = iter.next() {
        let text = raw.to_string_lossy();
        if !literal && text == "--" {
            literal = true;
            if closed || max == 0 {
                extras.push(text.into_owned());
            } else {
                accepted.push(raw.clone());
            }
        } else if !literal && option_like(&text) {
            closed |= seen > 0 && seen >= required;
            if text == "-h" {
                accepted.push(raw.clone());
                break;
            }
            let (label, inline) = text
                .split_once('=')
                .map_or((text.as_ref(), None), |(k, v)| (k, Some(v)));
            let Some(prefix) = label.strip_prefix("--") else {
                extras.push(text.into_owned());
                continue;
            };
            let mut hits = options.iter().filter(|(name, _)| name.starts_with(prefix));
            let Some(first) = hits.next() else {
                extras.push(text.into_owned());
                continue;
            };
            let &(name, arg) = if let Some(exact) = options.iter().find(|(s, _)| *s == prefix) {
                exact
            } else if let Some(second) = hits.next() {
                let choices = [first, second]
                    .into_iter()
                    .chain(hits)
                    .map(|(s, _)| format!("--{s}"))
                    .collect::<Vec<_>>()
                    .join(", ");
                return Err(scan_error(
                    accepted,
                    cmd.get_name(),
                    &format!("ambiguous option: {text} could match {choices}"),
                ));
            } else {
                first
            };
            if !arg.get_action().takes_values()
                && let Some(value) = inline
            {
                return Err(scan_error(
                    accepted,
                    cmd.get_name(),
                    &format!("argument --{name}: ignored explicit argument '{value}'"),
                ));
            }
            if arg.get_action().takes_values() && inline.is_none() {
                let Some(value) = iter.next_if(|v| !option_like(&v.to_string_lossy())) else {
                    return Err(scan_error(
                        accepted,
                        cmd.get_name(),
                        &format!("argument --{name}: expected one argument"),
                    ));
                };
                accepted.push(format!("--{name}").into());
                accepted.push(value.clone());
            } else {
                accepted.push(
                    inline
                        .map_or_else(|| format!("--{name}"), |v| format!("--{name}={v}"))
                        .into(),
                );
                if matches!(name, "help" | "version") {
                    break;
                }
            }
        } else if closed || seen >= max {
            extras.push(text.into_owned());
        } else {
            seen += 1;
            accepted.push(raw.clone());
        }
    }
    Ok(())
}

fn diagnostic(err: &clap::Error, command: &str, argv: &[OsString]) -> Option<String> {
    let get = |c| err.get(c).map(ToString::to_string).unwrap_or_default();
    let raw = get(C::InvalidArg);
    let arg = argument(&raw);
    let val = get(C::InvalidValue);
    let mut scope = command;
    let msg = match err.kind() {
        K::MissingSubcommand | K::DisplayHelpOnMissingArgumentOrSubcommand => {
            "the following arguments are required: command".to_owned()
        }
        K::MissingRequiredArgument => format!(
            "the following arguments are required: {}",
            raw.split(", ").map(argument).collect::<Vec<_>>().join(", ")
        ),
        K::ArgumentConflict => {
            let prior = argument(&get(C::PriorArg));
            let pos = |s: &str| argv.iter().position(|v| v == s);
            if pos(&arg) < pos(&prior) {
                format!("argument {prior}: not allowed with argument {arg}")
            } else {
                format!("argument {arg}: not allowed with argument {prior}")
            }
        }
        K::InvalidValue
            if val.is_empty()
                && argv.iter().any(|v| v == arg.as_str())
                && !argv
                    .windows(2)
                    .any(|v| v[0] == arg.as_str() && v[1].is_empty()) =>
        {
            format!("argument {arg}: expected one argument")
        }
        K::InvalidValue => {
            let choices = get(C::ValidValue)
                .split(", ")
                .map(|s| format!("'{s}'"))
                .collect::<Vec<_>>()
                .join(", ");
            format!("argument {arg}: invalid choice: '{val}' (choose from {choices})")
        }
        K::ValueValidation => {
            let reason = std::error::Error::source(err)?.to_string();
            format!("argument {arg}: {reason}")
        }
        K::InvalidSubcommand => {
            let choices = Cli::command()
                .get_subcommands()
                .filter(|s| {
                    !matches!(
                        s.get_name(),
                        "skills" | "backup" | "restore" | "namespace" | "archive" | "gc"
                    )
                })
                .map(|s| format!("'{}'", s.get_name()))
                .collect::<Vec<_>>()
                .join(", ");
            scope = "taskmem";
            format!(
                "argument command: invalid choice: '{}' (choose from {choices})",
                get(C::InvalidSubcommand)
            )
        }
        K::UnknownArgument => {
            scope = "taskmem";
            let from = argv.iter().position(|s| s.to_str() == Some(&raw));
            let args = from.map_or(raw, |i| {
                argv[i..]
                    .iter()
                    .map(|v| v.to_string_lossy())
                    .collect::<Vec<_>>()
                    .join(" ")
            });
            format!("unrecognized arguments: {args}")
        }
        _ => return None,
    };
    error_message(scope, &msg)
}

pub(super) fn parse(argv: impl IntoIterator<Item = OsString>) -> Result<Cli, ExitCode> {
    let argv: Vec<_> = argv.into_iter().collect();
    let index = command_index(&argv);
    let name = index.and_then(|i| argv[i].to_str()).unwrap_or("taskmem");
    let native = matches!(
        name,
        "skills"
            | "mcp"
            | "backup"
            | "restore"
            | "archive"
            | "namespace"
            | "gc"
            | "changes"
            | "lease"
    );
    let mut accepted = Vec::new();
    let mut extras = Vec::new();
    if native || argv.is_empty() {
        accepted.extend_from_slice(&argv);
    } else {
        let mut schema = Cli::command();
        schema.build();
        accepted.push(argv[0].clone());
        scan(
            &schema,
            &argv[1..index.unwrap_or(argv.len())],
            &mut accepted,
            &mut extras,
        )?;
        if let Some(i) = index {
            accepted.push(argv[i].clone());
            if let Some(cmd) = schema.find_subcommand(name) {
                scan(cmd, &argv[i + 1..], &mut accepted, &mut extras)?;
            }
        }
    }
    let err = match Cli::try_parse_from(&accepted) {
        Ok(cli) if extras.is_empty() => return Ok(cli),
        Ok(_) => {
            return Err(reject(
                "taskmem",
                &format!("unrecognized arguments: {}", extras.join(" ")),
            ));
        }
        Err(err) => err,
    };
    if err.use_stderr() {
        if !native && let Some(msg) = diagnostic(&err, name, &accepted) {
            let _ = io::stderr().write_all(msg.as_bytes());
        } else {
            let _ = err.print();
        }
        return Err(ExitCode::from(2));
    }
    let rendered = match err.kind() {
        K::DisplayVersion => format!("TaskMem {}\n", crate::VERSION),
        K::DisplayHelp => help(name).map_or_else(|| err.to_string(), str::to_owned),
        _ => err.to_string(),
    };
    let result = super::stdout(rendered.as_bytes());
    Err(
        if result.map_or_else(|err| err.cli_type == "BrokenPipeError", |()| true) {
            ExitCode::SUCCESS
        } else {
            ExitCode::FAILURE
        },
    )
}
