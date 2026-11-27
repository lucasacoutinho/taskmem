//! Offline installation of the bundled, destination-owned portable skill.
use crate::{
    domain::{StoreError, StoreResult},
    features::digest::sha256_hex,
    service::backup::{publish_dir, sync_dir},
};
use serde_json::{Value, json};
use std::{
    fs::{self, File},
    io::{self, Write},
    path::{Path, PathBuf},
};

pub const SKILL: &str = include_str!("../assets/skills/taskmem/SKILL.md");
const ASSET: &str = "SKILL.md";
const MANIFEST: &str = ".taskmem-manifest.json";

pub fn list() -> Value {
    json!({"skills":[{"name":"taskmem","targets":["codex","agents","claude"],"scopes":["project","user"]}]})
}
fn manifest() -> Value {
    json!({"version":1,"skill":"taskmem","files":{(ASSET):sha256_hex(SKILL.as_bytes())}})
}
fn destination(target: &str, scope: &str, project_root: &Path) -> StoreResult<PathBuf> {
    let dot = match target {
        "agents" | "codex" => ".agents",
        "claude" => ".claude",
        _ => {
            return Err(StoreError::invalid(
                "target must be codex, agents or claude",
            ));
        }
    };
    let base = match scope {
        "project" => {
            let root = project_root.canonicalize()?;
            if !root.is_dir() {
                return Err(StoreError::invalid("project root must be a directory"));
            }
            root.ancestors()
                .find(|p| p.join(".git").exists())
                .unwrap_or(&root)
                .to_owned()
        }
        "user" => std::env::home_dir()
            .ok_or_else(|| StoreError::invalid("could not resolve user home"))?
            .canonicalize()?,
        _ => return Err(StoreError::invalid("scope must be project or user")),
    };
    let mut dest = base;
    for leaf in [dot, "skills", "taskmem"] {
        dest.push(leaf);
        match fs::symlink_metadata(&dest) {
            Ok(m) if !m.is_dir() || is_link(&m) => {
                return Err(StoreError::conflict(
                    "skill path contains a link or non-directory",
                ));
            }
            Err(e) if e.kind() != io::ErrorKind::NotFound => return Err(e.into()),
            _ => {}
        }
    }
    Ok(dest)
}
fn is_link(m: &fs::Metadata) -> bool {
    #[cfg(windows)]
    {
        use std::os::windows::fs::MetadataExt;
        if m.file_attributes() & 0x400 != 0 {
            return true;
        }
    }
    m.file_type().is_symlink()
}
fn owned_file(p: &Path) -> StoreResult<Option<Vec<u8>>> {
    match fs::symlink_metadata(p) {
        Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(None),
        Ok(m) if !m.is_file() || is_link(&m) => Ok(None),
        Err(e) => Err(e.into()),
        Ok(_) => Ok(Some(fs::read(p)?)),
    }
}
fn state(dest: &Path) -> StoreResult<&'static str> {
    if !dest.try_exists()? {
        return Ok("absent");
    }
    let Some(raw) = owned_file(&dest.join(MANIFEST))? else {
        return Ok("conflict");
    };
    if serde_json::from_slice::<Value>(&raw).ok().as_ref() != Some(&manifest()) {
        return Ok("conflict");
    }
    Ok(
        if owned_file(&dest.join(ASSET))?.as_deref() == Some(SKILL.as_bytes()) {
            "installed"
        } else {
            "conflict"
        },
    )
}
pub fn status(target: &str, scope: &str, project_root: &Path) -> StoreResult<Value> {
    let dest = destination(target, scope, project_root)?;
    Ok(json!({"target":target,"scope":scope,"destination":dest,"status":state(&dest)?}))
}
fn synced_file(p: &Path, bytes: &[u8]) -> StoreResult<()> {
    let mut f = File::create_new(p)?;
    f.write_all(bytes)?;
    f.sync_all()?;
    Ok(())
}
pub fn install(
    target: &str,
    scope: &str,
    project_root: &Path,
    dry_run: bool,
) -> StoreResult<Value> {
    let dest = destination(target, scope, project_root)?;
    let current = state(&dest)?;
    if current == "conflict" {
        return Err(StoreError::conflict(
            "skill destination contains unowned or edited files",
        ));
    }
    let changed = current == "absent";
    let parent = dest.parent().unwrap();
    if changed && !dry_run {
        fs::create_dir_all(parent)?;
        let stage = tempfile::Builder::new()
            .prefix(".taskmem-install-")
            .tempdir_in(parent)?;
        synced_file(&stage.path().join(ASSET), SKILL.as_bytes())?;
        synced_file(
            &stage.path().join(MANIFEST),
            &serde_json::to_vec_pretty(&manifest())?,
        )?;
        sync_dir(stage.path())?;
        #[cfg(feature = "failpoints")]
        crate::platform::failpoints::stop("skill_before_publish")?;
        match publish_dir(stage.path(), &dest) {
            Err(e) if e.kind() == io::ErrorKind::AlreadyExists && state(&dest)? == "installed" => {
                return Ok(json!({
                    "target":target,
                    "scope": scope,
                    "destination": dest,
                    "status": "installed",
                    "changed": false,
                    "dry_run": false
                }));
            }
            result => result?,
        }
        #[cfg(feature = "failpoints")]
        crate::platform::failpoints::stop("skill_after_publish")?;
        sync_dir(parent)?;
        sync_dir(parent.parent().unwrap())?;
        sync_dir(parent.parent().unwrap().parent().unwrap())?;
    }
    Ok(json!({
        "target":target,
        "scope": scope,
        "destination": dest,
        "status": if dry_run{current}else{"installed"},
        "changed": changed,
        "dry_run": dry_run
    }))
}
pub fn uninstall(
    target: &str,
    scope: &str,
    project_root: &Path,
    dry_run: bool,
) -> StoreResult<Value> {
    let dest = destination(target, scope, project_root)?;
    let current = state(&dest)?;
    if current == "conflict" {
        return Err(StoreError::conflict(
            "installed skill was edited or ownership cannot be verified",
        ));
    }
    if current == "installed" && !dry_run {
        fs::remove_file(dest.join(ASSET))?;
        fs::remove_file(dest.join(MANIFEST))?;
        sync_dir(&dest)?;
        if fs::read_dir(&dest)?.next().is_none() {
            fs::remove_dir(&dest)?
        }
        sync_dir(dest.parent().unwrap())?;
    }
    Ok(json!({
        "target":target,
        "scope": scope,
        "destination": dest,
        "status": if dry_run{current}else{"absent"},
        "changed": current=="installed",
        "dry_run": dry_run
    }))
}
