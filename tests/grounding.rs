//! Deterministic synthetic readers using the public Store API.
use serde_json::Value;
use sha2::{Digest, Sha256};
use taskmem::{
    domain::{Claim, EventKind},
    service::{Note, Store, StoreConfig},
};

const SEEDS: u64 = 32;
const RECORDS: usize = 4;
const SOURCE_BUDGET: usize = 944;
const VERIFY_BUDGET: usize = 256;
const PROBES: usize = 3;

#[derive(Clone, Debug, PartialEq, Eq)]
struct Question {
    text: String,
    alias: String,
    color: Option<String>,
}
#[derive(Clone)]
struct Case {
    q: Question,
    alias_key: String,
    target_key: String,
    answer: bool,
    old_answer: bool,
}
#[derive(Default, Clone, Debug, PartialEq, Eq)]
struct Outcome {
    answer: Option<bool>,
    probes: usize,
    examined: usize,
    source_chars: usize,
    verification_chars: usize,
}
#[derive(Default, Debug, PartialEq, Eq)]
struct Summary {
    correct: usize,
    wrong: usize,
    prior_compatible_wrong: usize,
    unresolved: usize,
    probes: usize,
    examined: usize,
    source_chars: usize,
    verification_chars: usize,
}
impl Summary {
    fn add(&mut self, c: &Case, o: &Outcome) {
        match o.answer {
            Some(a) if a == c.answer => self.correct += 1,
            Some(a) => {
                self.wrong += 1;
                if a == c.old_answer && c.old_answer != c.answer {
                    self.prior_compatible_wrong += 1;
                }
            }
            None => self.unresolved += 1,
        }
        self.probes += o.probes;
        self.examined += o.examined;
        self.source_chars += o.source_chars;
        self.verification_chars += o.verification_chars;
    }
}
fn note(s: &str) -> Note {
    Note {
        text: s.into(),
        kind: EventKind::Note,
        key: None,
        source: None,
        tags: vec![],
        pin: false,
        event_time: None,
        idempotency_key: None,
    }
}
fn next(rng: &mut u64) -> u64 {
    *rng = rng
        .wrapping_mul(6364136223846793005)
        .wrapping_add(1442695040888963407);
    *rng >> 32
}
fn shuffle<T>(items: &mut [T], rng: &mut u64) {
    for i in (1..items.len()).rev() {
        items.swap(i, next(rng) as usize % (i + 1));
    }
}

fn history(seed: u64) -> (Store, Vec<Case>) {
    let mut rng = seed ^ 0x9e3779b97f4a7c15;
    let mut store =
        Store::open_with_clock(StoreConfig::new(":memory:", "grounding"), || 1000.0).unwrap();
    let aliases: Vec<_> = (0..5).map(|i| format!("harbor{seed}x{i}")).collect();
    let keys: Vec<_> = (0..5)
        .map(|_| format!("alias.k{:08x}", next(&mut rng)))
        .collect();
    let akey = &keys[0];
    let old_key = format!("service.s{seed}x0.color");
    let new_key = format!("service.s{seed}x1.color");
    let colors = ["blue", "green", "amber", "violet"];
    let current = colors[next(&mut rng) as usize % colors.len()];
    let old = colors[(colors.iter().position(|x| *x == current).unwrap() + 1) % colors.len()];
    let mut setup: Vec<(String, String)> = (0..4)
        .map(|i| {
            (
                format!("service.s{seed}x{i}.color"),
                colors[(i + seed as usize) % 4].to_string(),
            )
        })
        .collect();
    setup[0].1 = old.into();
    setup[1].1 = old.into();
    shuffle(&mut setup, &mut rng);
    for (key, value) in setup {
        store.fact(&key, &value, None).unwrap();
    }
    store.fact(akey, &old_key, None).unwrap();
    store
        .note(&note(&format!("Report {} color {old}.", aliases[0])))
        .unwrap();
    store.fact(&new_key, current, None).unwrap();
    store.fact(akey, &new_key, None).unwrap();
    for (i, key) in keys.iter().enumerate().take(4).skip(1) {
        store
            .fact(key, &format!("service.s{seed}x{i}.color"), None)
            .unwrap();
    }
    let mut notes = vec![
        format!("Catalog {} key {akey}.", aliases[0]),
        format!("Catalog {} key {}.", aliases[4], keys[4]),
        format!("Report {} color {old}.", aliases[0]),
        format!("Report {} registered yes.", aliases[0]),
        format!("Report {} registered yes.", aliases[4]),
    ];
    for i in 1..4 {
        notes.push(format!(
            "Catalog {} key {}; report color {}.",
            aliases[i], keys[i], colors[i]
        ));
    }
    shuffle(&mut notes, &mut rng);
    for text in notes {
        store.note(&note(&text)).unwrap();
    }
    let color_case = |color: &str| Case {
        q: Question {
            text: format!("Is {} serving {color}?", aliases[0]),
            alias: aliases[0].clone(),
            color: Some(color.into()),
        },
        alias_key: akey.clone(),
        target_key: new_key.clone(),
        answer: color == current,
        old_answer: color == old,
    };
    let registered = |i: usize, exists: bool| Case {
        q: Question {
            text: format!("Is {} registered?", aliases[i]),
            alias: aliases[i].clone(),
            color: None,
        },
        alias_key: keys[i].clone(),
        target_key: String::new(),
        answer: exists,
        old_answer: exists,
    };
    (
        store,
        vec![
            color_case(current),
            color_case(old),
            registered(0, true),
            registered(4, false),
        ],
    )
}
fn parse_question(text: &str) -> Question {
    let words: Vec<_> = text.trim_end_matches('?').split_whitespace().collect();
    assert_eq!(words[0], "Is");
    let color = if words[2] == "serving" {
        Some(words[3].to_string())
    } else {
        assert_eq!(words[2], "registered");
        None
    };
    Question {
        text: text.into(),
        alias: words[1].into(),
        color,
    }
}

#[derive(Clone)]
struct Source {
    key: String,
    text: String,
    truncated: bool,
}
impl Source {
    fn from_value(item: &Value) -> Self {
        Self {
            key: item["key"].as_str().unwrap_or("").into(),
            text: item["text"].as_str().unwrap().into(),
            truncated: item["excerpt_truncated"].as_bool().unwrap_or(false),
        }
    }
    fn compact(&self) -> String {
        format!(
            "key={}\ntext={}\ntruncated={}\n",
            self.key, self.text, self.truncated
        )
    }
}
#[derive(Clone, Copy)]
enum Policy {
    Recent,
    Lexical,
    Hybrid,
    Catalog,
}
fn sources(store: &Store, text: &str, policy: Policy) -> (Vec<Source>, usize) {
    let (items, examined) = match policy {
        Policy::Recent => {
            let end = store.stats().unwrap()["source_revision"].as_i64().unwrap();
            let items = ((end - RECORDS as i64 + 1).max(0)..=end)
                .rev()
                .map(|seq| store.zoom(seq, None).unwrap()["items"][0].clone())
                .collect();
            (items, 0)
        }
        Policy::Lexical | Policy::Hybrid | Policy::Catalog => {
            let mode = if matches!(policy, Policy::Lexical) {
                "lexical"
            } else {
                "hybrid"
            };
            let r = store
                .recall(text, RECORDS, SOURCE_BUDGET, mode, false)
                .unwrap();
            assert!(r["chars"].as_u64().unwrap() as usize <= SOURCE_BUDGET);
            (
                r["matches"].as_array().unwrap().clone(),
                r["retrieval"]["examined_records"].as_u64().unwrap() as usize,
            )
        }
    };
    let items: Vec<_> = items.iter().map(Source::from_value).collect();
    assert!(items.len() <= RECORDS);
    assert!(
        items
            .iter()
            .map(|s| s.compact().chars().count())
            .sum::<usize>()
            <= SOURCE_BUDGET
    );
    (items, examined)
}
fn source_outcome(items: &[Source], examined: usize) -> Outcome {
    Outcome {
        examined,
        source_chars: items.iter().map(|s| s.compact().chars().count()).sum(),
        ..Outcome::default()
    }
}
fn report_reader(store: &Store, text: &str) -> Outcome {
    let q = parse_question(text);
    let (items, examined) = sources(store, text, Policy::Recent);
    let mut out = source_outcome(&items, examined);
    let prefix = format!("Report {} ", q.alias);
    for item in items.iter().filter(|item| !item.truncated) {
        if let Some(rest) = item.text.strip_prefix(&prefix) {
            out.answer = if let Some(color) = &q.color {
                rest.strip_prefix("color ")
                    .map(|value| value.trim_end_matches('.') == color)
            } else {
                rest.strip_prefix("registered ")
                    .map(|value| value.trim_end_matches('.') == "yes")
            };
            if out.answer.is_some() {
                break;
            }
        }
    }
    out
}

// These projections are the only verification fields supplied to the reader.
fn lookup_projection(r: &Value, key: &str) -> String {
    format!(
        "lookup key={key} value={} revision={} latest={} reads={}\n",
        r["answer"][key], r["revision"], r["latest_revision"], r["reads_used"]
    )
}
fn verify_projection(r: &Value) -> String {
    format!(
        "verify revision={} latest={} reads={} status={} answer={} first={}\n",
        r["revision"],
        r["latest_revision"],
        r["reads_used"],
        r["status"],
        r["answer"],
        r["checks"][0]["matched"]
    )
}
fn retrieve(store: &Store, q: &Question, policy: Policy) -> (Vec<Source>, usize) {
    let prefix = format!("Catalog {} key", q.alias);
    let query = if matches!(policy, Policy::Catalog) {
        &prefix
    } else {
        &q.text
    };
    sources(store, query, policy)
}
fn verified_reader(store: &mut Store, text: &str, policy: Policy) -> Outcome {
    let q = parse_question(text);
    let prefix = format!("Catalog {} key ", q.alias);
    let (items, examined) = retrieve(store, &q, policy);
    let key = items
        .iter()
        .filter(|item| !item.truncated)
        .find_map(|item| {
            item.text
                .strip_prefix(&prefix)?
                .split(';')
                .next()
                .map(|s| s.trim_end_matches('.').to_owned())
        });
    verify_key(store, source_outcome(&items, examined), key, q.color)
}
fn verify_key(
    store: &mut Store,
    mut out: Outcome,
    key: Option<String>,
    color: Option<String>,
) -> Outcome {
    let Some(key) = key else { return out };
    let lookup = store.lookup(std::slice::from_ref(&key), 1, None).unwrap();
    out.verification_chars += lookup_projection(&lookup, &key).chars().count();
    out.probes += lookup["reads_used"].as_u64().unwrap() as usize;
    let revision = lookup["revision"].as_i64().unwrap();
    assert_eq!(lookup["latest_revision"], revision);
    let claims = if let Some(color) = color {
        let Some(target) = lookup["answer"][&key].as_str() else {
            assert!(out.verification_chars <= VERIFY_BUDGET);
            return out;
        };
        vec![
            Claim::Equals {
                key: key.clone(),
                equals: target.into(),
            },
            Claim::Equals {
                key: target.into(),
                equals: color,
            },
        ]
    } else {
        vec![Claim::Exists { key, exists: true }]
    };
    let verified = store.verify(&claims, 2, Some(revision)).unwrap();
    out.verification_chars += verify_projection(&verified).chars().count();
    out.probes += verified["reads_used"].as_u64().unwrap() as usize;
    assert_eq!(verified["revision"], revision);
    assert_eq!(verified["latest_revision"], revision);
    assert_eq!(verified["status"], "verified");
    if claims.len() == 2 {
        assert_eq!(verified["checks"][0]["matched"], true);
    }
    out.answer = verified["answer"].as_bool();
    assert!(out.probes <= PROBES && out.verification_chars <= VERIFY_BUDGET);
    out
}
fn oracle(store: &mut Store, c: &Case) -> Outcome {
    let claim = match &c.q.color {
        Some(color) => Claim::Equals {
            key: c.target_key.clone(),
            equals: color.clone(),
        },
        None => Claim::Exists {
            key: c.alias_key.clone(),
            exists: true,
        },
    };
    let r = store.verify(&[claim], PROBES, None).unwrap();
    assert_eq!(r["revision"], r["latest_revision"]);
    let out = Outcome {
        answer: r["answer"].as_bool(),
        probes: r["reads_used"].as_u64().unwrap() as usize,
        verification_chars: verify_projection(&r).chars().count(),
        ..Outcome::default()
    };
    assert!(out.verification_chars <= VERIFY_BUDGET);
    out
}

#[test]
fn paired_synthetic_grounding() {
    let mut totals: [Summary; 6] = Default::default();
    let mut pairs = [[0usize; 3]; 4];
    for seed in 0..SEEDS {
        let (mut store, cases) = history(seed);
        let mut scores = [0usize; 6];
        for c in cases {
            assert_eq!(parse_question(&c.q.text), c.q);
            let outcomes = [
                oracle(&mut store, &c),
                report_reader(&store, &c.q.text),
                verified_reader(&mut store, &c.q.text, Policy::Recent),
                verified_reader(&mut store, &c.q.text, Policy::Lexical),
                verified_reader(&mut store, &c.q.text, Policy::Hybrid),
                verified_reader(&mut store, &c.q.text, Policy::Catalog),
            ];
            assert_eq!(outcomes[0].answer, Some(c.answer));
            assert_eq!(outcomes[1], report_reader(&store, &c.q.text));
            for (idx, policy) in [
                Policy::Recent,
                Policy::Lexical,
                Policy::Hybrid,
                Policy::Catalog,
            ]
            .into_iter()
            .enumerate()
            {
                assert_eq!(
                    outcomes[idx + 2],
                    verified_reader(&mut store, &c.q.text, policy)
                );
                assert!(outcomes[idx + 2].answer.is_none_or(|a| a == c.answer));
            }
            for (i, (s, o)) in totals.iter_mut().zip(outcomes.iter()).enumerate() {
                assert!(
                    o.probes <= PROBES
                        && o.source_chars <= SOURCE_BUDGET
                        && o.verification_chars <= VERIFY_BUDGET
                );
                scores[i] += usize::from(o.answer == Some(c.answer));
                s.add(&c, o);
            }
        }
        for (i, (left, right)) in [(3, 4), (3, 2), (4, 2), (5, 4)].into_iter().enumerate() {
            pairs[i][match scores[left].cmp(&scores[right]) {
                std::cmp::Ordering::Greater => 0,
                std::cmp::Ordering::Equal => 1,
                std::cmp::Ordering::Less => 2,
            }] += 1;
        }
    }
    assert_eq!(totals[1].prior_compatible_wrong, 32);
    assert_eq!(totals[5].correct, SEEDS as usize * 4);
    assert_eq!(pairs[3], [29, 3, 0]);
    for (name, s) in [
        "oracle",
        "recent-report",
        "recent+verify",
        "lexical+verify",
        "hybrid+verify",
        "catalog+verify",
    ]
    .into_iter()
    .zip(totals.iter())
    {
        assert_eq!(s.correct + s.wrong + s.unresolved, SEEDS as usize * 4);
        println!("{name}: {s:?}");
    }
    for (name, result) in [
        "lexical vs hybrid",
        "lexical vs recent",
        "hybrid vs recent",
        "catalog vs hybrid",
    ]
    .into_iter()
    .zip(pairs)
    {
        assert_eq!(result.iter().sum::<usize>(), SEEDS as usize);
        println!(
            "{name}: win/tie/loss = {}/{}/{} histories",
            result[0], result[1], result[2]
        );
    }
    println!(
        "{SEEDS} seeded histories, 4 questions each; <= {RECORDS} records, {SOURCE_BUDGET} compact source chars, {VERIFY_BUDGET} compact verification chars, {PROBES} key probes per question. Source projection: key, text, truncation; verification projection: lookup value and pin, verify pin and result. Question text and protocol metadata excluded. Examined is retrieval-reported eligible records, not CPU operations."
    );
}

// One question per held-out history. Each reader sees each alias only once.
// Assign half of each question type to each treatment, then reverse assignments.
fn assignments(reader: u64) -> Vec<(u64, usize, Policy)> {
    let mut rng = 137;
    let mut seeds: Vec<_> = (SEEDS..2 * SEEDS).collect();
    shuffle(&mut seeds, &mut rng);
    let mut rows: Vec<_> = seeds
        .into_iter()
        .enumerate()
        .map(|(i, seed)| {
            let policy = if (i / 4) % 2 == reader as usize {
                Policy::Hybrid
            } else {
                Policy::Catalog
            };
            (seed, i % 4, policy)
        })
        .collect();
    shuffle(&mut rows, &mut (rng ^ reader));
    rows
}
fn packet(reader: u64) -> String {
    let mut text = String::new();
    for (i, (seed, index, policy)) in assignments(reader).into_iter().enumerate() {
        let (store, cases) = history(seed);
        let q = &cases[index].q;
        let (items, _) = retrieve(&store, q, policy);
        text.push_str(&format!("\n{} {}\n", i + 1, q.text));
        for item in items {
            text.push_str(&item.compact());
        }
    }
    text
}

#[test]
fn replay_blinded_reader_requests() {
    let data: Value =
        serde_json::from_str(include_str!("fixtures/grounding_readers.json")).unwrap();
    let mut totals: [Summary; 2] = Default::default();
    let mut answered = [[false; SEEDS as usize]; 2];
    for reader in 0..2 {
        let text = packet(reader);
        let digest = hex::encode(Sha256::digest(text.as_bytes()));
        if std::env::var_os("TASKMEM_SHOW_PACKETS").is_some() {
            println!("BEGIN {reader} {digest}\n{text}END {reader}");
        }
        let record = &data["packets"][reader as usize];
        assert_eq!(record["sha256"], digest);
        let replies: Vec<Option<(String, String)>> =
            serde_json::from_value(record["responses"].clone()).unwrap();
        let rows = assignments(reader);
        assert_eq!(rows.len(), replies.len());
        for ((seed, index, policy), reply) in rows.into_iter().zip(replies) {
            let (mut store, cases) = history(seed);
            let c = &cases[index];
            let (items, examined) = retrieve(&store, &c.q, policy);
            let mut out = source_outcome(&items, examined);
            let displayed = items.iter().any(|item| {
                !item.truncated
                    && item.text == format!("Catalog {} key {}.", c.q.alias, c.alias_key)
            });
            assert_eq!(reply.is_some(), displayed, "reader {reader} seed {seed}");
            if let Some((key, request)) = reply {
                let color = (request != "exists").then_some(request);
                assert_eq!(key, c.alias_key);
                assert_eq!(color, c.q.color);
                out = verify_key(&mut store, out, Some(key), color);
            }
            let arm = usize::from(matches!(policy, Policy::Catalog));
            totals[arm].add(c, &out);
            answered[arm][(seed - SEEDS) as usize] = out.answer == Some(c.answer);
        }
    }
    println!("blinded raw {:?}, catalog {:?}", totals[0], totals[1]);
    assert_eq!(totals[0].wrong + totals[1].wrong, 0);
    assert_eq!(totals[1].correct, SEEDS as usize);
    assert_eq!(answered[0].iter().filter(|&&ok| !ok).count(), 19);
}
