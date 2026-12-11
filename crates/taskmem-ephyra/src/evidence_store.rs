use ephyra::gens;
use std::collections::BTreeMap;
use taskmem::{domain::Claim, service::Store};

#[ephyra::test(config = crate::coverage_for_store("taskmem"))]
fn keyed_fact_lookup_verify_and_read_fact_match_oracle(
    #[ephyra(gen = gens::vec((gens::int(0u8..=4), gens::int(0u8..=3))).len(1..=12))] writes: Vec<(
        u8,
        u8,
    )>,
    #[ephyra(gen = gens::vec(gens::int(0u8..=5)).len(1..=8))] probe_ids: Vec<u8>,
    #[ephyra(gen = gens::int(0usize..=6))] max_reads: usize,
    #[ephyra(gen = gens::int(0usize..=20))] fact_budget: usize,
) {
    let mut store = Store::open_memory("ephyra-evidence").unwrap();
    let mut oracle: BTreeMap<String, String> = BTreeMap::new();
    let mut key_seqs: BTreeMap<String, i64> = BTreeMap::new();

    for (k_id, v_id) in writes {
        let key = format!("k{k_id}");
        let val = format!("value-{v_id}-{}", "x".repeat(usize::from(v_id) * 3));
        let receipt = store.fact(&key, &val, None).unwrap();
        let seq = receipt["seq"].as_i64().unwrap();
        oracle.insert(key.clone(), val);
        key_seqs.insert(key, seq);
    }

    let keys: Vec<String> = probe_ids.iter().map(|id| format!("k{id}")).collect();
    let lookup = store.lookup(&keys, max_reads, None).unwrap();
    let reads_used = lookup["reads_used"].as_u64().unwrap() as usize;
    assert!(reads_used <= max_reads);
    if lookup["status"] == "complete" {
        let answer = lookup["answer"].as_object().unwrap();
        for key in &keys {
            let expected = oracle
                .get(key)
                .map(|s| serde_json::Value::String(s.clone()));
            assert_eq!(
                answer.get(key).cloned(),
                Some(expected.unwrap_or(serde_json::Value::Null))
            );
        }
    }

    // Verify true conjunction passes when budget covers distinct keys.
    let true_claims: Vec<Claim> = keys
        .iter()
        .map(|key| match oracle.get(key) {
            Some(v) => Claim::Equals {
                key: key.clone(),
                equals: v.clone(),
            },
            None => Claim::Exists {
                key: key.clone(),
                exists: false,
            },
        })
        .collect();
    let verified = store.verify(&true_claims, max_reads, None).unwrap();
    let v_reads = verified["reads_used"].as_u64().unwrap() as usize;
    assert!(v_reads <= max_reads);
    if verified["status"] == "verified" {
        assert_eq!(verified["answer"], serde_json::Value::Bool(true));
    }

    // Single-key read_fact matches absent/present/abstain contract.
    for key in &keys {
        let rf = store.read_fact(key, fact_budget).unwrap();
        match oracle.get(key) {
            None => assert_eq!(rf["status"], "absent"),
            Some(v) if v.chars().count() <= fact_budget => {
                assert_eq!(rf["status"], "present");
                assert_eq!(rf["text"].as_str(), Some(v.as_str()));
            }
            Some(_) => assert_eq!(rf["status"], "abstain"),
        }
    }

    // Revising a recorded fact invalidates the historical pin captured before the edit.
    let pinned_rev = lookup["revision"].as_i64().unwrap();
    if let Some((key, &seq)) = key_seqs.iter().next() {
        store.revise(seq, "revised-value").unwrap();
        let stale = store.lookup(std::slice::from_ref(key), 1, Some(pinned_rev));
        assert!(
            stale.is_err(),
            "stale pin must be rejected after in-place fact edit"
        );
        let fresh = store.lookup(std::slice::from_ref(key), 1, None).unwrap();
        assert_eq!(fresh["answer"][key].as_str(), Some("revised-value"));
    }
}
