use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{
    fs,
    io::{self, BufRead, BufReader, Write},
    path::{Path, PathBuf},
    process::{Child, Command, Stdio},
    sync::{
        OnceLock,
        mpsc::{self, Receiver},
    },
    thread,
    time::Duration,
};

#[cfg(unix)]
pub const SPEC: &str = r#"{"family":"full","rho":"1/4","epsilon":"13/32","horizon":8}"#;
#[cfg(unix)]
pub const G1: &[&str] = &["model-advance", "port", "0", "1"];
#[cfg(all(unix, feature = "failpoints"))]
pub const G2: &[&str] = &["model-advance", "port", "1", "0"];
pub const WAIT: Duration = Duration::from_secs(60);

struct Artifact {
    path: PathBuf,
    sha: String,
    external: bool,
}
fn artifact() -> &'static Artifact {
    static BIN: OnceLock<Artifact> = OnceLock::new();
    BIN.get_or_init(|| {
        let built = Path::new(env!("CARGO_BIN_EXE_taskmem"));
        let (path, expected, class) = match (
            std::env::var_os("TASKMEM_RECOVERY_BIN"),
            std::env::var("TASKMEM_RECOVERY_SHA256").ok(),
        ) {
            (Some(p), Some(h)) => (
                PathBuf::from(p),
                Some(h),
                if cfg!(feature = "failpoints") {
                    "failpoints"
                } else {
                    "shipping"
                },
            ),
            (None, None) => (
                built.into(),
                None,
                if cfg!(feature = "failpoints") {
                    "failpoints"
                } else {
                    "cargo conformance"
                },
            ),
            _ => panic!("supply both the absolute executable and its receipt SHA-256"),
        };
        assert!(path.is_absolute());
        let bytes = fs::read(&path).unwrap();
        let marker = b"TASKMEM_TEST_FAILPOINT";
        let has_hooks = bytes.windows(marker.len()).any(|w| w == marker);
        assert_eq!(
            has_hooks,
            cfg!(feature = "failpoints"),
            "wrong artifact class"
        );
        let sha = hex::encode(Sha256::digest(bytes));
        if let Some(h) = &expected {
            assert_eq!(h, &sha, "wrong executable digest");
        }
        eprintln!("recovery {class} {} sha256={sha}", path.display());
        Artifact {
            path,
            sha,
            external: expected.is_some(),
        }
    })
}
pub fn binary_path() -> &'static Path {
    let bin = artifact();
    if bin.external {
        let mut hash = Sha256::new();
        io::copy(&mut fs::File::open(&bin.path).unwrap(), &mut hash).unwrap();
        assert_eq!(
            hex::encode(hash.finalize()),
            bin.sha,
            "executable changed since its build receipt"
        );
    }
    &bin.path
}
pub fn command(root: &Path, args: &[&str]) -> Command {
    let mut cmd = Command::new(binary_path());
    cmd.current_dir(root)
        .args(["--db", "store", "--namespace", "default"])
        .args(args)
        .env_remove("TASKMEM_TEST_FAILPOINT")
        .env_remove("TASKMEM_PROFILE_OWNER");
    cmd
}
pub fn run(root: &Path, args: &[&str]) -> Value {
    let out = command(root, args).output().unwrap();
    assert!(
        out.status.success(),
        "{args:?} {}",
        String::from_utf8_lossy(&out.stderr)
    );
    serde_json::from_slice(&out.stdout).unwrap()
}
#[cfg(unix)]
pub fn model(root: &Path) {
    run(root, &["model-create", "port", "register", SPEC]);
}
#[cfg(unix)]
pub fn arena_file(root: &Path) -> PathBuf {
    root.join("store.sidecars")
        .join(taskmem::storage::arena::filename("default"))
}

pub struct Process(pub Child);
impl Process {
    pub fn kill(&mut self) {
        self.0.kill().unwrap();
        let status = self.0.wait().unwrap();
        #[cfg(unix)]
        {
            use std::os::unix::process::ExitStatusExt;
            assert_eq!(status.signal(), Some(9));
        }
        #[cfg(not(unix))]
        assert!(!status.success());
    }
}
impl Drop for Process {
    fn drop(&mut self) {
        let _ = self.0.kill();
        let _ = self.0.wait();
    }
}
fn lines(stream: impl io::Read + Send + 'static) -> Receiver<String> {
    let (tx, rx) = mpsc::channel();
    thread::spawn(move || {
        for line in BufReader::new(stream).lines() {
            let Ok(s) = line else { break };
            if tx.send(s).is_err() {
                break;
            }
        }
    });
    rx
}

pub struct Mcp {
    pub child: Process,
    replies: Receiver<String>,
    id: u64,
}
impl Mcp {
    pub fn open(root: &Path) -> Self {
        let mut c = command(root, &["mcp", "--tools", "full"])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .unwrap();
        let replies = lines(c.stdout.take().unwrap());
        let mut s = Self {
            child: Process(c),
            replies,
            id: 0,
        };
        s.rpc("initialize",json!({"protocolVersion":"2025-11-25","clientInfo":{"name":"synthetic","version":"1"},"capabilities":{}}));
        s.send(json!({"jsonrpc":"2.0","method":"notifications/initialized"}));
        s
    }
    fn send(&mut self, v: Value) {
        writeln!(self.child.0.stdin.as_mut().unwrap(), "{v}").unwrap();
    }
    fn rpc(&mut self, method: &str, params: Value) -> Value {
        self.id += 1;
        self.send(json!({"jsonrpc":"2.0","id":self.id,"method":method,"params":params}));
        let reply: Value = serde_json::from_str(&self.replies.recv_timeout(WAIT).unwrap()).unwrap();
        assert_eq!(reply["id"], self.id, "{reply}");
        assert!(reply.get("error").is_none(), "{reply}");
        reply["result"].clone()
    }
    pub fn call(&mut self, name: &str, args: Value) -> Value {
        let r = self.rpc("tools/call", json!({"name":name,"arguments":args}));
        assert_eq!(r["isError"], false, "{r}");
        r["structuredContent"].clone()
    }
}

#[cfg(feature = "failpoints")]
pub mod faults {
    use super::*;
    use std::{collections::BTreeSet, io::Read};
    pub fn seed() -> u64 {
        std::env::var("TASKMEM_TEST_SEED")
            .unwrap_or_else(|_| "0".into())
            .parse()
            .expect("unsigned recovery seed")
    }
    pub fn rule(point: &str, action: Value) -> Value {
        json!({"point":point,"action":action,"occurrence":1})
    }
    pub fn controlled(mut cmd: Command) -> (Process, Box<dyn Write>, Receiver<String>) {
        cmd.stdout(Stdio::piped());
        #[cfg(unix)]
        {
            use std::os::{fd::OwnedFd, unix::net::UnixStream};
            let (parent, child) = UnixStream::pair().unwrap();
            cmd.stderr(Stdio::from(OwnedFd::from(child)));
            let proc = Process(cmd.spawn().unwrap());
            let replies = lines(parent.try_clone().unwrap());
            (proc, Box::new(parent), replies)
        }
        #[cfg(windows)]
        {
            let mut child = Process(
                cmd.stdin(Stdio::piped())
                    .stderr(Stdio::piped())
                    .spawn()
                    .unwrap(),
            );
            let input = child.0.stdin.take().unwrap();
            let replies = lines(child.0.stderr.take().unwrap());
            (child, Box::new(input), replies)
        }
    }
    pub struct Actor {
        pub child: Process,
        events: Receiver<String>,
        control: Box<dyn Write>,
        pub trace: Vec<Value>,
        context: Value,
    }
    impl Actor {
        pub fn start(
            root: &Path,
            actor: &str,
            args: &[&str],
            rules: Vec<Value>,
            mutation: Option<&str>,
        ) -> Self {
            let original_revision = if root.join("store").is_file() {
                use taskmem::{service::Store, storage::io::sqlite::OpenMode};
                let mut config = taskmem::service::StoreConfig::new(root.join("store"), "default");
                config.mode = OpenMode::ReadOnlyExisting;
                Some(Store::open(config).unwrap().lookup(&[], 0, None).unwrap()["revision"].clone())
            } else {
                None
            };
            let selected = rules
                .iter()
                .map(|r| r["point"].as_str().unwrap())
                .collect::<BTreeSet<_>>()
                .into_iter()
                .collect::<Vec<_>>()
                .join(",");
            let plan = json!({"actor":actor,"rules":rules,"mutation":mutation});
            let mut cmd = command(root, args);
            cmd.env("TASKMEM_TEST_FAILPOINT", selected);
            let (child, mut control, events) = controlled(cmd);
            writeln!(control, "{plan}").unwrap();
            let case = thread::current().name().unwrap_or("recovery").to_owned();
            static FIXTURE_HASH: OnceLock<String> = OnceLock::new();
            let context = json!({"case":case,"args":args,"plan":plan,"binary_sha256":artifact().sha,
                "fixture_sha256":FIXTURE_HASH.get_or_init(||hex::encode(Sha256::digest(include_bytes!("../fixtures/contract.json")))),
                "seed":seed(),"original_revision":original_revision,
                "replay":format!("TASKMEM_TEST_SEED={} cargo test --offline --locked --release --features failpoints --test recovery -- {case} --exact",seed())});
            Self {
                child,
                events,
                control,
                trace: Vec::new(),
                context,
            }
        }
        pub fn next(&mut self) -> Value {
            let line = self
                .events
                .recv_timeout(WAIT)
                .expect("child failed to reach boundary");
            let v: Value = serde_json::from_str(&line)
                .unwrap_or_else(|_| panic!("unexpected child output {line}"));
            assert!(v.get("point").is_some(), "{v}");
            assert_eq!(v["actor"], self.context["plan"]["actor"]);
            self.trace.push(v.clone());
            v
        }
        pub fn at(&mut self, point: &str) -> Value {
            let v = self.next();
            assert_eq!(v["point"], point);
            v
        }
        pub fn resume(&mut self) {
            writeln!(self.control, "continue").unwrap();
        }
        pub fn end(&mut self, code: i32) -> Value {
            let mut diagnostic = String::new();
            loop {
                match self.events.recv_timeout(WAIT) {
                    Ok(s) => {
                        assert!(!s.contains("\"point\":"), "unhandled barrier {s}");
                        diagnostic.push_str(&s);
                    }
                    Err(mpsc::RecvTimeoutError::Disconnected) => break,
                    Err(e) => panic!("child completion watchdog: {e}"),
                }
            }
            let mut out = String::new();
            self.child
                .0
                .stdout
                .as_mut()
                .unwrap()
                .read_to_string(&mut out)
                .unwrap();
            assert_eq!(
                self.child.0.wait().unwrap().code(),
                Some(code),
                "{diagnostic} {out}"
            );
            if code == 0 {
                assert!(diagnostic.is_empty(), "{diagnostic}");
                serde_json::from_str(&out).unwrap()
            } else {
                assert!(out.is_empty(), "unexpected receipt {out}");
                serde_json::from_str(&diagnostic).unwrap()
            }
        }
    }
    impl Drop for Actor {
        fn drop(&mut self) {
            if thread::panicking() {
                eprintln!("{} trace={:?}", self.context, self.trace);
            }
        }
    }
}
