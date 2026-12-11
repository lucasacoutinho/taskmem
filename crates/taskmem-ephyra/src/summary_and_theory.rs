use ephyra::gens;
use serde_json::json;
use taskmem::{domain::EventKind, math::theory, service::Store, storage::events::Note};

#[ephyra::test(config = crate::coverage_for_store("taskmem"))]
fn dyadic_nap_merge_zoom_and_invalidation_preserve_sources(
    #[ephyra(gen = gens::int(2usize..=10))] count: usize,
    #[ephyra(gen = gens::int(0usize..=9))] edit_pick: usize,
) {
    let mut store = Store::open_memory("ephyra-summary").unwrap();
    for i in 0..count {
        store
            .note(&Note {
                text: format!("event payload {i}"),
                key: None,
                kind: EventKind::Note,
                idempotency_key: None,
                source: None,
                tags: vec![],
                pin: false,
                event_time: None,
            })
            .unwrap();
    }

    // Drain all dyadic summary levels bottom-up with exact digest verification.
    let mut merged = 0usize;
    loop {
        let nap = store.nap(8).unwrap();
        let tasks = nap["tasks"].as_array().unwrap();
        if tasks.is_empty() {
            break;
        }
        for task in tasks {
            let lo = task["lo"].as_i64().unwrap();
            let hi = task["hi"].as_i64().unwrap();
            let digest = task["expected_digest"].as_str().unwrap();

            // Wrong digest must be rejected with conflict.
            assert!(
                store
                    .merge(lo, hi, "bad", Some("0".repeat(64).as_str()))
                    .is_err()
            );

            store
                .merge(lo, hi, &format!("summary {lo}..{hi}"), Some(digest))
                .unwrap();
            merged += 1;

            // Zooming an aligned dyadic block returns its two children.
            let zoomed = store.zoom(lo, Some(hi)).unwrap();
            assert_eq!(zoomed["items"].as_array().unwrap().len(), 2);
            assert_eq!(zoomed["leaf"], false);
        }
    }
    assert!(merged >= count / 2);

    // Unaligned zoom returns exact contiguous leaves (<= 16 events).
    if count >= 3 {
        let span = store.zoom(0, Some(2)).unwrap();
        assert_eq!(span["items"].as_array().unwrap().len(), 3);
    }

    // Revising a leaf invalidates its ancestor summaries and leaves sources readable.
    let target_seq = (edit_pick % count) as i64;
    let edited = store.revise(target_seq, "updated leaf text").unwrap();
    assert_eq!(edited["changed"], true);
    let leaf = store.zoom(target_seq, None).unwrap();
    assert_eq!(leaf["leaf"], true);
    assert_eq!(leaf["items"][0]["text"], "updated leaf text");
}

#[ephyra::test(config = crate::coverage_for("taskmem"))]
fn theory_six_state_and_probe_ordering_properties(
    #[ephyra(gen = gens::vec(gens::int(0u8..=1)).len(0..=24))] bits: Vec<u8>,
    #[ephyra(gen = gens::int(0u8..=2))] age: u8,
) {
    let mut state = theory::run("six_state", "start", &json!({})).unwrap()["state"]
        .as_u64()
        .unwrap();
    for &b in &bits {
        let stepped = theory::run("six_state", "step", &json!({"state": state, "symbol": b}))
            .unwrap()["state"]
            .as_u64()
            .unwrap();
        assert_eq!(
            stepped,
            u64::from(taskmem_scalar::six_state_step(state as u8, b))
        );
        state = stepped;
    }
    let encoded = theory::run("six_state", "encode", &json!({"history": bits})).unwrap()["state"]
        .as_u64()
        .unwrap();
    assert_eq!(state, encoded);

    let elapsed = bits.len() as u64;
    let read = theory::run(
        "six_state",
        "read",
        &json!({"state": state, "age": age, "elapsed": elapsed}),
    );
    if u64::from(age) <= elapsed {
        assert!(read.is_ok());
    } else {
        assert!(read.is_err());
    }
}
