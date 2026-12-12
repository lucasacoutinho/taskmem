use crate::domain::{StoreError, StoreResult};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{
    env, fs, io,
    path::{Path, PathBuf},
    process::{Command, Stdio},
};

type Files = &'static [(&'static str, &'static [u8])];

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

fn unpack(files: Files, root: &Path) -> io::Result<()> {
    for (name, contents) in files {
        let path = root.join(name);
        fs::create_dir_all(path.parent().expect("bundled relative path"))?;
        fs::write(path, contents)?;
    }
    Ok(())
}

fn cache(files: Files, prefix: &str, name: &str, compiler: &[u8]) -> StoreResult<PathBuf> {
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

fn stage(dest: &Path, files: Files) -> StoreResult<tempfile::TempDir> {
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
    const FILES: Files = &[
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
