//! Offline installation of the bundled, destination-owned portable skill.
use crate::{
    domain::{StoreError, StoreResult},
    features::digest::sha256_hex,
    service::backup::{publish_dir, sync_dir},
    storage::io::filesystem::is_symlink_or_reparse,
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
fn manifest(digest: &str) -> Value {
    json!({"version":1,"skill":"taskmem","files":{(ASSET):digest}})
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
            Ok(m) if !m.is_dir() || is_symlink_or_reparse(&m) => {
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
fn owned_file(p: &Path) -> StoreResult<Option<Vec<u8>>> {
    match fs::symlink_metadata(p) {
        Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(None),
        Ok(m) if !m.is_file() || is_symlink_or_reparse(&m) => Ok(None),
        Err(e) => Err(e.into()),
        Ok(_) => Ok(Some(fs::read(p)?)),
    }
}
#[derive(Debug, Eq, PartialEq)]
enum State {
    Absent,
    Installed,
    Outdated(String),
    Conflict,
}

impl State {
    fn name(&self) -> &'static str {
        match self {
            Self::Absent => "absent",
            Self::Installed => "installed",
            Self::Outdated(_) => "outdated",
            Self::Conflict => "conflict",
        }
    }
}

fn state(dest: &Path) -> StoreResult<State> {
    if !dest.try_exists()? {
        return Ok(State::Absent);
    }
    let Some(raw) = owned_file(&dest.join(MANIFEST))? else {
        return Ok(State::Conflict);
    };
    let Some(bytes) = owned_file(&dest.join(ASSET))? else {
        return Ok(State::Conflict);
    };
    let Ok(mut recorded) = serde_json::from_slice::<Value>(&raw) else {
        return Ok(State::Conflict);
    };
    let digest = sha256_hex(&bytes);
    let previous = recorded
        .as_object_mut()
        .and_then(|o| o.remove("upgrading_from"));
    if let Some(previous) = previous {
        // An interrupted two-file upgrade can have either the old or the new asset.
        let Some(next) = recorded["files"][ASSET].as_str() else {
            return Ok(State::Conflict);
        };
        if recorded == manifest(next) && (next == digest || previous.as_str() == Some(&digest)) {
            return Ok(State::Outdated(digest));
        }
    } else if recorded == manifest(&digest) {
        return Ok(if bytes == SKILL.as_bytes() {
            State::Installed
        } else {
            State::Outdated(digest)
        });
    }
    Ok(State::Conflict)
}
pub fn status(target: &str, scope: &str, project_root: &Path) -> StoreResult<Value> {
    let dest = destination(target, scope, project_root)?;
    Ok(json!({"target":target,"scope":scope,"destination":dest,"status":state(&dest)?.name()}))
}
fn synced_file(p: &Path, bytes: &[u8]) -> StoreResult<()> {
    let mut f = File::create_new(p)?;
    f.write_all(bytes)?;
    f.sync_all()?;
    Ok(())
}
/// Read-only or lock-holding typestate for a skill destination directory.
/// Filesystem mutations are only available on `SkillTarget<Locked>`.
struct Unlocked;
struct Locked {
    _lock: File,
}

struct SkillTarget<S> {
    dest: PathBuf,
    _state: S,
}

impl SkillTarget<Unlocked> {
    fn resolve(target: &str, scope: &str, project_root: &Path) -> StoreResult<Self> {
        Ok(Self {
            dest: destination(target, scope, project_root)?,
            _state: Unlocked,
        })
    }

    fn state(&self) -> StoreResult<State> {
        state(&self.dest)
    }

    // All mutators share a stable lock even when the destination directory is removed.
    fn lock(self, create_parent: bool) -> StoreResult<Option<SkillTarget<Locked>>> {
        let parent = self.dest.parent().unwrap();
        if create_parent {
            fs::create_dir_all(parent)?;
        } else if !parent.try_exists()? {
            return Ok(None);
        }
        let mut options = File::options();
        options.create(true).truncate(false).read(true).write(true);
        #[cfg(unix)]
        {
            use std::os::unix::fs::OpenOptionsExt;
            options.mode(0o600).custom_flags(
                (rustix::fs::OFlags::NOFOLLOW | rustix::fs::OFlags::NONBLOCK).bits() as i32,
            );
        }
        #[cfg(windows)]
        {
            use std::os::windows::fs::OpenOptionsExt;
            options.custom_flags(
                windows_sys::Win32::Storage::FileSystem::FILE_FLAG_OPEN_REPARSE_POINT,
            );
        }
        let lock = options.open(parent.join(".taskmem-skill.lock"))?;
        let metadata = lock.metadata()?;
        if !metadata.is_file() || is_symlink_or_reparse(&metadata) {
            return Err(StoreError::conflict(
                "skill lock path is not a regular file",
            ));
        }
        lock.lock()?;
        Ok(Some(SkillTarget {
            dest: self.dest,
            _state: Locked { _lock: lock },
        }))
    }
}

impl SkillTarget<Locked> {
    fn state(&self) -> StoreResult<State> {
        state(&self.dest)
    }

    fn upgrade(&self, previous_digest: &str, latest: &Value) -> StoreResult<()> {
        let mut transition = latest.clone();
        transition["upgrading_from"] = json!(previous_digest);
        replace_owned_file(
            &self.dest,
            MANIFEST,
            &serde_json::to_vec_pretty(&transition)?,
        )?;
        replace_owned_file(&self.dest, ASSET, SKILL.as_bytes())?;
        replace_owned_file(&self.dest, MANIFEST, &serde_json::to_vec_pretty(latest)?)?;
        Ok(())
    }

    /// Returns `true` if a new skill directory was published, or `false` if a peer installed first.
    fn fresh_install(&self, latest: &Value) -> StoreResult<bool> {
        let parent = self.dest.parent().unwrap();
        let stage = tempfile::Builder::new()
            .prefix(".taskmem-install-")
            .tempdir_in(parent)?;
        synced_file(&stage.path().join(ASSET), SKILL.as_bytes())?;
        synced_file(
            &stage.path().join(MANIFEST),
            &serde_json::to_vec_pretty(latest)?,
        )?;
        sync_dir(stage.path())?;
        #[cfg(feature = "failpoints")]
        crate::platform::failpoints::stop("skill_before_publish")?;
        match publish_dir(stage.path(), &self.dest) {
            Err(e)
                if e.kind() == io::ErrorKind::AlreadyExists
                    && state(&self.dest)? == State::Installed =>
            {
                return Ok(false);
            }
            result => result?,
        }
        #[cfg(feature = "failpoints")]
        crate::platform::failpoints::stop("skill_after_publish")?;
        sync_dir(parent)?;
        sync_dir(parent.parent().unwrap())?;
        sync_dir(parent.parent().unwrap().parent().unwrap())?;
        Ok(true)
    }

    fn remove(&self) -> StoreResult<()> {
        fs::remove_file(self.dest.join(ASSET))?;
        fs::remove_file(self.dest.join(MANIFEST))?;
        sync_dir(&self.dest)?;
        if fs::read_dir(&self.dest)?.next().is_none() {
            fs::remove_dir(&self.dest)?;
        }
        sync_dir(self.dest.parent().unwrap())?;
        Ok(())
    }
}

fn replace_owned_file(dest: &Path, name: &str, bytes: &[u8]) -> StoreResult<()> {
    let mut stage = tempfile::NamedTempFile::new_in(dest)?;
    stage.write_all(bytes)?;
    stage.as_file().sync_all()?;
    stage.persist(dest.join(name)).map_err(|e| e.error)?;
    sync_dir(dest)?;
    Ok(())
}

pub fn install(
    target: &str,
    scope: &str,
    project_root: &Path,
    dry_run: bool,
) -> StoreResult<Value> {
    let resolved = SkillTarget::resolve(target, scope, project_root)?;
    if dry_run {
        let current = resolved.state()?;
        if current == State::Conflict {
            return Err(StoreError::conflict(
                "skill destination contains unowned or edited files",
            ));
        }
        return Ok(json!({
            "target": target,
            "scope": scope,
            "destination": resolved.dest,
            "status": current.name(),
            "changed": current != State::Installed,
            "dry_run": true
        }));
    }
    let locked = resolved
        .lock(true)?
        .expect("create_parent=true always acquires lock");
    let current = locked.state()?;
    if current == State::Conflict {
        return Err(StoreError::conflict(
            "skill destination contains unowned or edited files",
        ));
    }
    let latest = manifest(&sha256_hex(SKILL.as_bytes()));
    let changed = match &current {
        State::Installed => false,
        State::Outdated(digest) => {
            locked.upgrade(digest, &latest)?;
            true
        }
        State::Absent => locked.fresh_install(&latest)?,
        State::Conflict => unreachable!("rejected above"),
    };
    Ok(json!({
        "target": target,
        "scope": scope,
        "destination": locked.dest,
        "status": "installed",
        "changed": changed,
        "dry_run": false
    }))
}

pub fn uninstall(
    target: &str,
    scope: &str,
    project_root: &Path,
    dry_run: bool,
) -> StoreResult<Value> {
    let resolved = SkillTarget::resolve(target, scope, project_root)?;
    if dry_run {
        let current = resolved.state()?;
        if current == State::Conflict {
            return Err(StoreError::conflict(
                "installed skill was edited or ownership cannot be verified",
            ));
        }
        return Ok(json!({
            "target": target,
            "scope": scope,
            "destination": resolved.dest,
            "status": current.name(),
            "changed": current != State::Absent,
            "dry_run": true
        }));
    }
    let dest = resolved.dest.clone();
    let Some(locked) = resolved.lock(false)? else {
        return Ok(json!({
            "target": target,
            "scope": scope,
            "destination": dest,
            "status": "absent",
            "changed": false,
            "dry_run": false
        }));
    };
    let current = locked.state()?;
    if current == State::Conflict {
        return Err(StoreError::conflict(
            "installed skill was edited or ownership cannot be verified",
        ));
    }
    let changed = current != State::Absent;
    if changed {
        locked.remove()?;
    }
    Ok(json!({
        "target": target,
        "scope": scope,
        "destination": locked.dest,
        "status": "absent",
        "changed": changed,
        "dry_run": false
    }))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn prior_bundle_upgrades_or_uninstalls_without_claiming_user_edits() {
        let project = tempfile::tempdir().unwrap();
        let root = project.path();
        let dest = destination("agents", "project", root).unwrap();
        fs::create_dir_all(&dest).unwrap();
        fs::write(dest.join("user-file"), "keep me").unwrap();
        let old = b"previous bundled SKILL.md";
        let prior = || {
            fs::write(dest.join(ASSET), old).unwrap();
            fs::write(dest.join(MANIFEST), manifest(&sha256_hex(old)).to_string()).unwrap();
        };
        prior();
        assert_eq!(
            install("codex", "project", root, true).unwrap()["status"],
            "outdated"
        );
        assert_eq!(fs::read(dest.join(ASSET)).unwrap(), old);
        assert_eq!(
            install("agents", "project", root, false).unwrap()["changed"],
            true
        );
        assert_eq!(
            install("codex", "project", root, false).unwrap()["changed"],
            false
        );
        assert_eq!(fs::read_to_string(dest.join(ASSET)).unwrap(), SKILL);
        prior();
        fs::write(dest.join(ASSET), "user edit").unwrap();
        assert!(install("agents", "project", root, false).is_err());
        assert!(uninstall("agents", "project", root, false).is_err());
        assert_eq!(fs::read_to_string(dest.join(ASSET)).unwrap(), "user edit");
        prior();
        assert_eq!(
            uninstall("agents", "project", root, false).unwrap()["changed"],
            true
        );
        assert!(!dest.join(ASSET).exists());
        assert_eq!(
            fs::read_to_string(dest.join("user-file")).unwrap(),
            "keep me"
        );
    }

    #[test]
    fn interrupted_upgrade_recovers_from_either_asset_revision() {
        let project = tempfile::tempdir().unwrap();
        let root = project.path();
        let dest = destination("agents", "project", root).unwrap();
        fs::create_dir_all(&dest).unwrap();
        let old = b"old version";
        let latest = manifest(&sha256_hex(SKILL.as_bytes()));
        let mut transition = latest.clone();
        transition["upgrading_from"] = json!(sha256_hex(old));
        for bytes in [old.as_slice(), SKILL.as_bytes()] {
            fs::write(dest.join(ASSET), bytes).unwrap();
            fs::write(dest.join(MANIFEST), transition.to_string()).unwrap();
            install("agents", "project", root, false).unwrap();
            assert_eq!(state(&dest).unwrap(), State::Installed);
        }
    }
}
