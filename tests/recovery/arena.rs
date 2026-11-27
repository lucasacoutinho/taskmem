use super::{driver::*, faults::*};
use serde_json::json;
use std::{fs, path::Path};
use tempfile::{TempDir, tempdir};

const BATCH2: &[&str] = &["model-advance-batch", "port", "1", "[0]"];
const SINGLE3: &[&str] = &["model-advance", "port", "2", "1"];
const BATCH3: &[&str] = &["model-advance-batch", "port", "2", "[1]"];

// Encode the fixture independently of the production slot codec.
fn half(generation: u64, payload: u8, identity: &str) -> [u8; 64] {
    use sha2::{Digest, Sha256};
    let mut bytes = [0; 64];
    bytes[..8].copy_from_slice(&generation.to_le_bytes());
    bytes[8..12].copy_from_slice(&9u32.to_le_bytes());
    bytes[12..16].copy_from_slice(&1u32.to_le_bytes());
    bytes[47] = payload;
    bytes[48..60].copy_from_slice(&Sha256::digest(identity.as_bytes())[..12]);
    let crc = crc32c::crc32c(&bytes[..60]);
    bytes[60..].copy_from_slice(&crc.to_le_bytes());
    bytes
}
fn version(root: &Path) -> u64 {
    run(root, &["model-read", "port"])["version"]
        .as_u64()
        .unwrap()
}

struct History {
    dir: TempDir,
    // Last known durable image and identical visible image in histories E and S.
    before: Vec<u8>,
    visible: Vec<u8>,
    selected: usize,
    synced: bool,
}
impl History {
    fn new(synced: bool, swap: bool, batch: bool) -> Self {
        let dir = tempdir().unwrap();
        let root = dir.path();
        model(root);
        assert_eq!(run(root, G1)["version"], 1);
        let file = arena_file(root);
        let mut before = fs::read(&file).unwrap();
        assert_eq!(&before[64..], half(1, 1, "[0,1]"));
        if swap {
            before.rotate_left(64);
            fs::write(&file, &before).unwrap();
        }
        let args = if batch { BATCH2 } else { G2 };
        let (p, action) = if synced {
            ("arena_after_sync", "continue")
        } else {
            ("arena_successor_sync", "fail(EIO)")
        };
        let mut a = Actor::start(root, "initial", args, vec![rule(p, json!(action))], None);
        a.at(p);
        if synced {
            a.child.kill();
        } else {
            a.resume();
            assert_eq!(a.end(1)["type"], "OSError");
        }
        let visible = fs::read(file).unwrap();
        let selected = if swap { 64 } else { 0 };
        assert_eq!(
            &visible[selected..selected + 64],
            half(2, 2, if batch { r#"["batch",1,[0]]"# } else { "[1,0]" })
        );
        assert_eq!(version(root), 2);
        Self {
            dir,
            before,
            visible,
            selected,
            synced,
        }
    }
    fn root(&self) -> &Path {
        self.dir.path()
    }
    fn put(&self, data: &[u8]) {
        fs::write(arena_file(self.root()), data).unwrap();
    }
    fn actual(&self) -> Vec<u8> {
        fs::read(arena_file(self.root())).unwrap()
    }
    fn split(
        &self,
        args: &[&str],
        point: &str,
        n: usize,
        off: usize,
        mutation: Option<&str>,
    ) -> Actor {
        self.put(&self.visible);
        let action = if n == 0 {
            json!("continue")
        } else {
            json!({"prefix":n})
        };
        let mut a = Actor::start(
            self.root(),
            "reopened",
            args,
            vec![rule(point, action)],
            mutation,
        );
        assert_eq!(a.at(point)["detail"]["offset"], off);
        if n > 0 {
            a.resume();
            let completed = a.at(point);
            assert_eq!(completed["detail"], json!({"offset":off,"written":n}));
        }
        a.child.kill();
        a
    }
    // A process kill alone does not discard the OS page cache. Construct a
    // separate permitted writeback image from the last successful data sync.
    fn power_loss(&self, protecting: bool, off: usize, retained: &[u8]) -> Vec<u8> {
        let mut bytes = if protecting && !self.synced {
            self.before.clone()
        } else {
            self.visible.clone()
        };
        bytes[off..off + retained.len()].copy_from_slice(retained);
        bytes
    }
}

pub fn lost(point: &str) {
    let dir = tempdir().unwrap();
    let root = dir.path();
    model(root);
    run(root, G1);
    let mut a = Actor::start(
        root,
        "writer",
        G2,
        vec![rule(
            point,
            if point == "arena_torn_write" {
                json!({"prefix":32})
            } else {
                json!("continue")
            },
        )],
        None,
    );
    a.at(point);
    if point == "arena_torn_write" {
        a.resume();
        assert_eq!(a.at(point)["detail"]["written"], 32);
    }
    a.child.kill();
    let seen = version(root);
    match point {
        "arena_before_write" | "arena_torn_write" => assert_eq!(seen, 1),
        "arena_after_sync" => assert_eq!(seen, 2),
        _ => assert!([1, 2].contains(&seen)),
    }
    let r = run(root, G2);
    assert_eq!(r["duplicate"], seen == 2);
    assert_eq!(r["version"], 2);
    assert_eq!(run(root, G2)["duplicate"], true);
}
// Rotate the exhaustive sweep so a supplied seed also replays execution order.
fn prefixes() -> impl Iterator<Item = usize> {
    let seed = super::driver::faults::seed();
    (0..=64).map(move |i| (i + (seed % 65) as usize) % 65)
}

#[test]
fn recovery_arena_repair() {
    for synced in [false, true] {
        for batch in [false, true] {
            let h = History::new(synced, false, batch);
            let args = if batch { BATCH2 } else { G2 };
            for n in prefixes() {
                let _interrupted = h.split(args, "arena_repair_write", n, h.selected, None);
                assert_eq!(h.actual(), h.visible, "repair modified existing bytes");
                let loss = h.power_loss(true, h.selected, &h.visible[h.selected..h.selected + n]);
                h.put(&loss);
                let seen = version(h.root());
                assert!(
                    (if synced { 2..=2 } else { 1..=2 }).contains(&seen),
                    "repair prefix {n} history S={synced}"
                );
                let r = run(h.root(), args);
                assert_eq!(r["duplicate"], seen == 2);
                assert_eq!(r["version"], 2);
                assert_eq!(h.actual(), h.visible);
            }
            for (point, action) in [
                ("arena_repair_write", "fail(EIO)"),
                ("arena_repair_write", "zero_progress"),
                ("arena_repair_sync", "fail(EIO)"),
            ] {
                let mut a = Actor::start(
                    h.root(),
                    "retry",
                    args,
                    vec![rule(point, json!(action))],
                    None,
                );
                a.at(point);
                a.resume();
                assert_eq!(a.end(1)["type"], "OSError");
                assert_eq!(h.actual(), h.visible);
            }
            let wr = "arena_repair_write";
            let sync = "arena_repair_sync";
            let mut a = Actor::start(
                h.root(),
                "short",
                args,
                vec![
                    rule(wr, json!({"prefix":17})),
                    json!({"point":wr,"occurrence":2}),
                    rule(sync, json!("continue")),
                    rule("arena_successor_write", json!("continue")),
                ],
                None,
            );
            a.at(wr);
            a.resume();
            assert_eq!(a.at(wr)["detail"]["written"], 17);
            a.resume();
            assert_eq!(
                a.at(wr)["detail"],
                json!({"offset":h.selected+17,"remaining":47})
            );
            a.resume();
            a.at(sync);
            a.resume();
            let r = a.end(0);
            assert_eq!(r["duplicate"], true);
            assert_eq!(r["version"], 2);
            assert_eq!(h.actual(), h.visible);
        }
    }
}

#[test]
fn recovery_arena_successor() {
    for swap in [false, true] {
        for synced in [false, true] {
            for batch in [false, true] {
                let h = History::new(synced, swap, false);
                let args = if batch { BATCH3 } else { SINGLE3 };
                let next = half(3, 5, if batch { r#"["batch",2,[1]]"# } else { "[2,1]" });
                for protecting in [true, false] {
                    let (p, off, bytes) = if protecting {
                        (
                            "arena_repair_write",
                            h.selected,
                            &h.visible[h.selected..h.selected + 64],
                        )
                    } else {
                        ("arena_successor_write", 64 - h.selected, &next[..])
                    };
                    for n in prefixes() {
                        let _interrupted = h.split(args, p, n, off, None);
                        let mut expected = h.visible.clone();
                        expected[off..off + n].copy_from_slice(&bytes[..n]);
                        assert_eq!(h.actual(), expected, "{p} prefix {n}");
                        let loss = h.power_loss(protecting, off, &bytes[..n]);
                        h.put(&loss);
                        let seen = version(h.root());
                        let allowed = if protecting {
                            if synced { 2..=2 } else { 1..=2 }
                        } else {
                            2..=3
                        };
                        assert!(allowed.contains(&seen), "{p} prefix {n} saw {seen}");
                    }
                }
                h.put(&h.visible);
                let mut a = Actor::start(
                    h.root(),
                    "successor",
                    args,
                    [
                        "arena_repair_write",
                        "arena_repair_sync",
                        "arena_successor_write",
                        "arena_successor_sync",
                        "arena_after_sync",
                    ]
                    .map(|p| rule(p, json!("continue")))
                    .to_vec(),
                    None,
                );
                for point in [
                    "arena_repair_write",
                    "arena_repair_sync",
                    "arena_successor_write",
                    "arena_successor_sync",
                    "arena_after_sync",
                ] {
                    a.at(point);
                    a.resume();
                }
                let r = a.end(0);
                assert_eq!(r["duplicate"], false);
                assert_eq!(r["version"], 3);
                assert_eq!(version(h.root()), 3);
                assert_eq!(run(h.root(), args)["duplicate"], true);
                assert_eq!(&h.actual()[64 - h.selected..128 - h.selected], &next);
            }
        }
    }
}

pub fn fresh_errors() {
    let h = History::new(false, false, false);
    for (point, action) in [
        ("arena_repair_write", "zero_progress"),
        ("arena_repair_write", "fail(EIO)"),
        ("arena_repair_sync", "fail(EIO)"),
        ("arena_successor_write", "fail(EIO)"),
        ("arena_successor_sync", "fail(EIO)"),
    ] {
        h.put(&h.visible);
        let mut rules = vec![rule(point, json!(action))];
        if point.starts_with("arena_repair") {
            rules.push(rule("arena_successor_write", json!("continue")));
        }
        let mut a = Actor::start(h.root(), "successor", SINGLE3, rules, None);
        a.at(point);
        a.resume();
        assert_eq!(a.end(1)["type"], "OSError");
        if point != "arena_successor_sync" {
            assert_eq!(h.actual(), h.visible);
        }
    }
}
#[test]
fn omitted_protection_permits_regression_to_generation_zero() {
    let h = History::new(false, false, false);
    let _interrupted = h.split(
        SINGLE3,
        "arena_successor_write",
        32,
        64,
        Some("skip_protection"),
    );
    let actual = h.actual();
    assert_eq!(&actual[64..96], &half(3, 5, "[2,1]")[..32]);
    let mut loss = h.before.clone();
    loss[64..96].copy_from_slice(&actual[64..96]);
    h.put(&loss);
    assert_eq!(
        version(h.root()),
        0,
        "IO-002 mutation must violate the G1 floor"
    );
}
