use super::input::expand_home;
#[path = "bundles.rs"]
mod bundles;
use crate::{
    domain::{StoreError, StoreResult},
    service::backup::publish_dir,
};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{
    env, fs, io,
    path::{Component, Path, PathBuf},
    process::{Command, Stdio},
};

fn private_stage(parent: &Path) -> io::Result<tempfile::TempDir> {
    #[cfg_attr(not(unix), allow(unused_mut, reason = "only Unix sets a mode"))]
    let mut builder = tempfile::Builder::new();
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        builder.permissions(fs::Permissions::from_mode(0o700));
    }
    builder.tempdir_in(parent)
}

fn unpack(files: bundles::Files, root: &Path) -> io::Result<()> {
    for (name, contents) in files {
        let path = root.join(name);
        fs::create_dir_all(path.parent().expect("bundled relative path"))?;
        fs::write(path, contents)?;
    }
    Ok(())
}

pub(super) fn resolved(path: &Path) -> StoreResult<PathBuf> {
    let mut result = PathBuf::new();
    for c in std::path::absolute(expand_home(path)?)?.components() {
        if c == Component::ParentDir {
            result.pop();
        } else {
            result.push(c);
            match result.canonicalize() {
                Ok(p) => result = p,
                Err(e)
                    if matches!(
                        e.kind(),
                        io::ErrorKind::NotFound | io::ErrorKind::NotADirectory
                    ) => {}
                Err(e) => return Err(e.into()),
            }
        }
    }
    Ok(result)
}

pub(super) fn export(directory: &str) -> StoreResult<Value> {
    let dest = resolved(Path::new(directory))?;
    let installed = Path::new(env!("CARGO_MANIFEST_DIR")).join("manuscript");
    if installed.canonicalize().is_ok_and(|p| dest.starts_with(p)) {
        return Err(StoreError::invalid(
            "choose a destination outside the installed proof project",
        ));
    }
    if dest.try_exists()? {
        return Err(StoreError::invalid("proof export requires a new directory"));
    }
    let parent = dest
        .parent()
        .ok_or_else(|| StoreError::invalid("proof export requires a new directory"))?;
    fs::create_dir_all(parent)?;
    let stage = private_stage(parent)?;
    unpack(bundles::PROOF, stage.path())?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        for dir in [
            "CausalMemory",
            "TaskMemManuscript",
            "examples",
            "scripts",
            "",
        ] {
            if let Ok(meta) = fs::metadata(installed.join(dir)) {
                fs::set_permissions(
                    stage.path().join(dir),
                    fs::Permissions::from_mode(meta.permissions().mode() & 0o777),
                )?;
            }
        }
        fs::set_permissions(
            stage.path().join("scripts/check-wsl"),
            fs::Permissions::from_mode(0o755),
        )?;
    }
    publish_dir(stage.path(), &dest).map_err(|e| {
        if e.kind() == io::ErrorKind::AlreadyExists {
            StoreError::invalid("proof export destination already exists")
        } else {
            e.into()
        }
    })?;
    Ok(
        json!({"directory":dest,"lean_toolchain":include_str!("../../manuscript/lean-toolchain").trim()}),
    )
}

fn cache(files: bundles::Files, prefix: &str, name: &str, compiler: &[u8]) -> StoreResult<PathBuf> {
    let mut digest = Sha256::new();
    for (_, contents) in files {
        digest.update(contents);
        digest.update([0]);
    }
    digest.update(compiler);
    let digest = hex::encode(digest.finalize());
    let platform = match env::consts::OS {
        "macos" => "darwin",
        "windows" => "win32",
        other => other,
    };
    let arch = match (platform, env::consts::ARCH) {
        ("darwin", "aarch64") => "arm64",
        ("win32", "x86_64") => "AMD64",
        (_, arch) => arch,
    };
    let root = env::var_os("XDG_CACHE_HOME")
        .filter(|p| !p.is_empty())
        .map(PathBuf::from)
        .or_else(|| env::home_dir().map(|p| p.join(".cache")))
        .ok_or_else(|| StoreError::invalid("could not resolve user cache"))?;
    Ok(std::path::absolute(root)?
        .join("taskmem")
        .join(format!("{prefix}{platform}-{arch}-{}", &digest[..24]))
        .join(name))
}

fn stage(dest: &Path, files: bundles::Files) -> StoreResult<tempfile::TempDir> {
    let parent = dest.parent().expect("cache parent");
    fs::create_dir_all(parent.parent().expect("cache root"))?;
    #[cfg_attr(not(unix), allow(unused_mut, reason = "only Unix sets a mode"))]
    let mut builder = fs::DirBuilder::new();
    #[cfg(unix)]
    {
        use std::os::unix::fs::DirBuilderExt;
        builder.mode(0o700);
    }
    match builder.create(parent) {
        Err(e) if e.kind() == io::ErrorKind::AlreadyExists && parent.is_dir() => {}
        other => other?,
    }
    let dir = private_stage(parent)?;
    unpack(files, dir.path())?;
    Ok(dir)
}

fn lean_command(lake: &Path, project: &Path) -> Command {
    #[cfg(target_os = "linux")]
    if fs::read_to_string("/proc/sys/kernel/osrelease")
        .is_ok_and(|s| s.to_lowercase().contains("microsoft"))
    {
        let runtime = env::var_os("XDG_RUNTIME_DIR")
            .map(PathBuf::from)
            .unwrap_or_else(|| {
                PathBuf::from(format!("/run/user/{}", rustix::process::getuid().as_raw()))
            });
        let mut cmd = Command::new("systemd-run");
        cmd.env("XDG_RUNTIME_DIR", &runtime);
        if env::var_os("DBUS_SESSION_BUS_ADDRESS").is_none() {
            cmd.env(
                "DBUS_SESSION_BUS_ADDRESS",
                format!("unix:path={}/bus", runtime.display()),
            );
        }
        cmd.args(["--user", "--wait", "--pipe", "--collect", "--quiet"])
            .arg(format!("--working-directory={}", project.display()))
            .args([
                "-p",
                "MemoryHigh=1200M",
                "-p",
                "MemoryMax=1536M",
                "-p",
                "MemorySwapMax=0",
                "-p",
                "CPUQuota=100%",
                "-p",
                "TasksMax=32",
                "-p",
                "LimitCORE=0",
            ])
            .arg(format!(
                "--setenv=PATH={}",
                env::var("PATH").unwrap_or_default()
            ))
            .arg("--setenv=LEAN_NUM_THREADS=1")
            .args(["flock", "-n"])
            .arg(runtime.join("causal-memory-lean.lock"))
            .arg(lake);
        return cmd;
    }
    let _ = project;
    Command::new(lake)
}

fn lean(name: &str, prefix: &str, files: bundles::Files) -> StoreResult<Value> {
    let filename = format!("{name}{}", env::consts::EXE_SUFFIX);
    let dest = cache(files, prefix, &filename, b"")?;
    if !dest.is_file() {
        let paths = env::var_os("PATH").unwrap_or_default();
        let lake = env::split_paths(&paths)
            .map(|p| p.join(format!("lake{}", env::consts::EXE_SUFFIX)))
            .find(|p| {
                #[cfg(unix)]
                if rustix::fs::access(p, rustix::fs::Access::EXEC_OK).is_err() {
                    return false;
                }
                p.is_file()
            })
            .ok_or_else(|| {
                let toolchain = Path::new(env!("CARGO_MANIFEST_DIR"))
                    .join("manuscript")
                    .join("lean-toolchain");
                StoreError::invalid(format!(
                    "Install Lake and the toolchain in {} to build {name}",
                    toolchain.display()
                ))
            })?;
        let project = stage(&dest, files)?;
        let mut build = lean_command(&lake, project.path());
        let status = build
            .args(["build", name])
            .env("LEAN_NUM_THREADS", "1")
            .current_dir(project.path())
            .stdout(Stdio::from(io::stderr()))
            .status()?;
        if !status.success() {
            return Err(io::Error::other(format!(
                "{name} build failed. On WSL, check the shared Lean lock and user systemd service."
            ))
            .into());
        }
        fs::rename(
            project.path().join(".lake/build/bin").join(&filename),
            &dest,
        )?;
    }
    Ok(json!({"executable":dest}))
}

pub(super) fn build_profile() -> StoreResult<Value> {
    lean("profile", "", bundles::PROFILE)
}
pub(super) fn build_register() -> StoreResult<Value> {
    lean("bounded", "bounded-", bundles::BOUNDED)
}

pub(super) fn build_metric() -> StoreResult<Value> {
    if !cfg!(all(unix, target_endian = "little")) {
        return Err(StoreError::invalid(
            "The metric filter requires little-endian IEEE binary64 on POSIX",
        ));
    }
    let installed = env::current_exe()?.with_file_name(format!(
        "{}taskmem_metric{}",
        env::consts::DLL_PREFIX,
        env::consts::DLL_SUFFIX
    ));
    if installed.is_file() {
        return Ok(json!({"library":installed}));
    }
    const FILES: bundles::Files = &[
        ("metric_abi.rs", include_bytes!("metric_abi.rs")),
        ("filter.rs", include_bytes!("../math/metric/filter.rs")),
    ];
    let compiler = env::var_os("RUSTC").unwrap_or_else(|| "rustc".into());
    let identity = Command::new(&compiler).arg("-vV").output().map_err(|e| {
        if e.kind() == io::ErrorKind::NotFound {
            StoreError::invalid("Install a Rust compiler to build the metric filter")
        } else {
            e.into()
        }
    })?;
    if !identity.status.success() {
        return Err(io::Error::other("metric filter build failed").into());
    }
    let dest = cache(FILES, "metric-rust-v1-", "metric_scan.so", &identity.stdout)?;
    if !dest.is_file() {
        let project = stage(&dest, FILES)?;
        let artifact = project.path().join("metric_scan.so");
        let status = Command::new(compiler)
            .current_dir(project.path())
            .args([
                "--edition=2024",
                "--crate-type=cdylib",
                "-C",
                "opt-level=3",
                "-A",
                "dead_code",
                "metric_abi.rs",
                "-o",
            ])
            .arg(&artifact)
            .stdout(Stdio::from(io::stderr()))
            .status()?;
        if !status.success() {
            return Err(io::Error::other("metric filter build failed").into());
        }
        fs::rename(artifact, &dest)?;
    }
    Ok(json!({"library":dest}))
}
