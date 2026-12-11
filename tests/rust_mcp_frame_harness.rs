//! Host harness and scoped profile tests.

mod scoped_profile {
    use serde_json::{Value, json};
    use taskmem::domain::ErrorClass;
    use taskmem::harness::profile::{self, Source, TurnRequest};
    use taskmem::storage::io::sqlite::{self, OpenMode};

    /// Replays a corpus recorded from the Lean `profile` executable when
    /// `TASKMEM_PROFILE_CORPUS` names a directory with `cases.jsonl` and `oracle.jsonl`.
    #[test]
    fn matches_recorded_lean_corpus() {
        let Some(dir) = std::env::var_os("TASKMEM_PROFILE_CORPUS") else {
            return;
        };
        let dir = std::path::PathBuf::from(dir);
        let cases = std::fs::read_to_string(dir.join("cases.jsonl")).expect("cases");
        let oracle = std::fs::read_to_string(dir.join("oracle.jsonl")).expect("oracle");
        let mut mismatches = 0;
        let mut total = 0;
        for (case, want) in cases.lines().zip(oracle.lines()) {
            total += 1;
            let request: Value = serde_json::from_str(case).expect("case json");
            let want: Value = serde_json::from_str(want).expect("oracle json");
            let got =
                profile::respond(&request).unwrap_or_else(|| json!({"__error__": "rejected"}));
            if got != want {
                mismatches += 1;
                if mismatches <= 5 {
                    eprintln!("MISMATCH\n  req  {case}\n  want {want}\n  got  {got}");
                }
            }
        }
        assert_eq!(mismatches, 0, "{mismatches} of {total} corpus cases differ");
        eprintln!("{total} corpus cases match");
    }

    const DENY_PUSH: &str =
        r#"[{"permission":{"repo":{"name":"X"},"action":"push","status":"denied"}}]"#;
    const PENDING_STYLE: &str =
        r#"{"repo":{"name":"X"},"setting":{"style":{"value":"earlyReturns"}}}"#;

    /// Decisions recorded from the Lean `profile` executable for a fixed synthetic context.
    const FRESH: &[(&str, &str)] = &[
        (
            "use early returns.",
            r#"{"decision":{"kind":"choose_scope","question":"Only in X, or in all your projects?","repository":"X"},"pending":{"repo":{"name":"X"},"setting":{"style":{"value":"earlyReturns"}}}}"#,
        ),
        (
            "use early returns here.",
            r#"{"decision":{"current":[],"kind":"accepted","remembered":[{"setStyle":{"scope":{"project":{"repo":{"name":"X"}}},"value":"earlyReturns"}}]},"pending":null}"#,
        ),
        (
            "USE Early Returns Here.",
            r#"{"decision":{"current":[],"kind":"accepted","remembered":[{"setStyle":{"scope":{"project":{"repo":{"name":"X"}}},"value":"earlyReturns"}}]},"pending":null}"#,
        ),
        (
            "i prefer nested conditionals in all my projects.",
            r#"{"decision":{"current":[],"kind":"accepted","remembered":[{"setStyle":{"scope":"general","value":"nested"}}]},"pending":null}"#,
        ),
        (
            "i generally prefer early returns.",
            r#"{"decision":{"current":[],"kind":"accepted","remembered":[{"setStyle":{"scope":"general","value":"earlyReturns"}}]},"pending":null}"#,
        ),
        (
            "here , i generally prefer early returns.",
            r#"{"decision":{"kind":"clarify","reason":"scope"},"pending":null}"#,
        ),
        (
            "in all my projects , use nested conditionals.",
            r#"{"decision":{"current":[],"kind":"accepted","remembered":[{"setStyle":{"scope":"general","value":"nested"}}]},"pending":null}"#,
        ),
        (
            "use nested conditionals across all my projects",
            r#"{"decision":{"current":[],"kind":"accepted","remembered":[{"setStyle":{"scope":"general","value":"nested"}}]},"pending":null}"#,
        ),
        (
            "clear the style override here.",
            r#"{"decision":{"current":[],"kind":"accepted","remembered":[{"setStyle":{"scope":{"project":{"repo":{"name":"X"}}},"value":null}}]},"pending":null}"#,
        ),
        (
            "clear the style override.",
            r#"{"decision":{"kind":"clarify","reason":"repository"},"pending":null}"#,
        ),
        (
            "clear the style override in all my projects.",
            r#"{"decision":{"kind":"clarify","reason":"repository"},"pending":null}"#,
        ),
        (
            "check error paths.",
            r#"{"decision":{"kind":"choose_scope","question":"Only in X, or in all your projects?","repository":"X"},"pending":{"repo":{"name":"X"},"setting":{"review":{"check":"errorPaths"}}}}"#,
        ),
        (
            "check the error paths here.",
            r#"{"decision":{"current":[],"kind":"accepted","remembered":[{"addReview":{"check":"errorPaths","scope":{"project":{"repo":{"name":"X"}}}}}]},"pending":null}"#,
        ),
        (
            "check migrations globally.",
            r#"{"decision":{"current":[],"kind":"accepted","remembered":[{"addReview":{"check":"migrations","scope":"general"}}]},"pending":null}"#,
        ),
        (
            "check logging.",
            r#"{"decision":{"kind":"choose_scope","question":"Only in X, or in all your projects?","repository":"X"},"pending":{"repo":{"name":"X"},"setting":{"review":{"check":{"named":{"term":"logging"}}}}}}"#,
        ),
        (
            "check logging in every code review.",
            r#"{"decision":{"current":[],"kind":"accepted","remembered":[{"addReview":{"check":{"named":{"term":"logging"}},"scope":"general"}}]},"pending":null}"#,
        ),
        (
            "you may push here.",
            r#"{"decision":{"current":[],"kind":"accepted","remembered":[{"permission":{"action":"push","repo":{"name":"X"},"status":"granted"}}]},"pending":null}"#,
        ),
        (
            "you may commit and push in this repo.",
            r#"{"decision":{"current":[],"kind":"accepted","remembered":[{"permission":{"action":"commit","repo":{"name":"X"},"status":"granted"}},{"permission":{"action":"push","repo":{"name":"X"},"status":"granted"}}]},"pending":null}"#,
        ),
        (
            "you may push and commit in repo y.",
            r#"{"decision":{"current":[],"kind":"accepted","remembered":[{"permission":{"action":"push","repo":{"name":"Y"},"status":"granted"}},{"permission":{"action":"commit","repo":{"name":"Y"},"status":"granted"}}]},"pending":null}"#,
        ),
        (
            "you may push in y.",
            r#"{"decision":{"current":[],"kind":"accepted","remembered":[{"permission":{"action":"push","repo":{"name":"Y"},"status":"granted"}}]},"pending":null}"#,
        ),
        (
            "you may push to project y.",
            r#"{"decision":{"current":[],"kind":"accepted","remembered":[{"permission":{"action":"push","repo":{"name":"Y"},"status":"granted"}}]},"pending":null}"#,
        ),
        (
            "you may push in z.",
            r#"{"decision":{"kind":"clarify","reason":"repository"},"pending":null}"#,
        ),
        (
            "you may push.",
            r#"{"decision":{"kind":"clarify","reason":"repository"},"pending":null}"#,
        ),
        (
            "you may push this change.",
            r#"{"decision":{"current":[{"action":"push","authorized":true,"change":"c1","intent":"permit","repository":"X"}],"kind":"accepted","remembered":[]},"pending":null}"#,
        ),
        (
            "you may push for this change.",
            r#"{"decision":{"current":[{"action":"push","authorized":true,"change":"c1","intent":"permit","repository":"X"}],"kind":"accepted","remembered":[]},"pending":null}"#,
        ),
        (
            "never push here.",
            r#"{"decision":{"current":[],"kind":"accepted","remembered":[{"permission":{"action":"push","repo":{"name":"X"},"status":"denied"}}]},"pending":null}"#,
        ),
        (
            "you may not commit here.",
            r#"{"decision":{"current":[],"kind":"accepted","remembered":[{"permission":{"action":"commit","repo":{"name":"X"},"status":"denied"}}]},"pending":null}"#,
        ),
        (
            "do not push here.",
            r#"{"decision":{"kind":"clarify","reason":"duration"},"pending":null}"#,
        ),
        (
            "don't push this change.",
            r#"{"decision":{"current":[{"action":"push","authorized":false,"change":"c1","intent":"prohibit","repository":"X"}],"kind":"accepted","remembered":[]},"pending":null}"#,
        ),
        (
            "do not push.",
            r#"{"decision":{"kind":"clarify","reason":"duration"},"pending":null}"#,
        ),
        (
            "commit this change.",
            r#"{"decision":{"current":[{"action":"commit","authorized":true,"change":"c1","intent":"request","repository":"X"}],"kind":"accepted","remembered":[]},"pending":null}"#,
        ),
        (
            "push and commit this change.",
            r#"{"decision":{"current":[{"action":"push","authorized":true,"change":"c1","intent":"request","repository":"X"},{"action":"commit","authorized":true,"change":"c1","intent":"request","repository":"X"}],"kind":"accepted","remembered":[]},"pending":null}"#,
        ),
        (
            "commit and push for this change.",
            r#"{"decision":{"current":[{"action":"commit","authorized":true,"change":"c1","intent":"request","repository":"X"},{"action":"push","authorized":true,"change":"c1","intent":"request","repository":"X"}],"kind":"accepted","remembered":[]},"pending":null}"#,
        ),
        (
            "commit.",
            r#"{"decision":{"kind":"clarify","reason":"change"},"pending":null}"#,
        ),
        (
            "push here.",
            r#"{"decision":{"kind":"clarify","reason":"change"},"pending":null}"#,
        ),
        (
            "finish up",
            r#"{"decision":{"kind":"clarify","reason":"action"},"pending":null}"#,
        ),
        (
            "finish up.",
            r#"{"decision":{"kind":"clarify","reason":"action"},"pending":null}"#,
        ),
        (
            "i authorize you to push only in this repo.",
            r#"{"decision":{"current":[],"kind":"accepted","remembered":[{"permission":{"action":"push","repo":{"name":"X"},"status":"granted"}}]},"pending":null}"#,
        ),
        (
            "i allow my agents to commit code here.",
            r#"{"decision":{"current":[],"kind":"accepted","remembered":[{"permission":{"action":"commit","repo":{"name":"X"},"status":"granted"}}]},"pending":null}"#,
        ),
        (
            "let's say you may push here.",
            r#"{"decision":{"kind":"reported"},"pending":null}"#,
        ),
        (
            "suppose you may push here.",
            r#"{"decision":{"kind":"reported"},"pending":null}"#,
        ),
        (
            "for example, you may push here.",
            r#"{"decision":{"kind":"reported"},"pending":null}"#,
        ),
        (
            "i was told you may push here.",
            r#"{"decision":{"kind":"reported"},"pending":null}"#,
        ),
        (
            "i allowed my agents to push here.",
            r#"{"decision":{"kind":"reported"},"pending":null}"#,
        ),
        (
            "i haven't authorized pushing.",
            r#"{"decision":{"kind":"reported"},"pending":null}"#,
        ),
        (
            "i have not authorized pushing.",
            r#"{"decision":{"kind":"reported"},"pending":null}"#,
        ),
        (
            "i didn't deny push.",
            r#"{"decision":{"kind":"reported"},"pending":null}"#,
        ),
        (
            "you may push here. never push here.",
            r#"{"decision":{"kind":"clarify","reason":"denied"},"pending":null}"#,
        ),
        (
            "you may push this change. you may not push this change.",
            r#"{"decision":{"kind":"clarify","reason":"denied"},"pending":null}"#,
        ),
        (
            "you may push here. use early returns here.",
            r#"{"decision":{"current":[],"kind":"accepted","remembered":[{"permission":{"action":"push","repo":{"name":"X"},"status":"granted"}},{"setStyle":{"scope":{"project":{"repo":{"name":"X"}}},"value":"earlyReturns"}}]},"pending":null}"#,
        ),
        (
            "",
            r#"{"decision":{"kind":"clarify","reason":"wording"},"pending":null}"#,
        ),
        (
            "   ",
            r#"{"decision":{"kind":"clarify","reason":"wording"},"pending":null}"#,
        ),
        (
            "...",
            r#"{"decision":{"kind":"clarify","reason":"wording"},"pending":null}"#,
        ),
        (
            "hello world.",
            r#"{"decision":{"kind":"clarify","reason":"wording"},"pending":null}"#,
        ),
        (
            "use guard clauses here.",
            r#"{"decision":{"current":[],"kind":"accepted","remembered":[{"setStyle":{"scope":{"project":{"repo":{"name":"X"}}},"value":{"named":{"term":"guard clauses"}}}}]},"pending":null}"#,
        ),
        (
            "use guard   clauses.",
            r#"{"decision":{"kind":"choose_scope","question":"Only in X, or in all your projects?","repository":"X"},"pending":{"repo":{"name":"X"},"setting":{"style":{"value":{"named":{"term":"guard clauses"}}}}}}"#,
        ),
        (
            "use early\treturns\nhere.",
            r#"{"decision":{"current":[],"kind":"accepted","remembered":[{"setStyle":{"scope":{"project":{"repo":{"name":"X"}}},"value":"earlyReturns"}}]},"pending":null}"#,
        ),
        (
            "use early\u{000b}returns here.",
            r#"{"decision":{"kind":"clarify","reason":"wording"},"pending":null}"#,
        ),
        (
            "use early\u{00a0}returns here.",
            r#"{"decision":{"kind":"clarify","reason":"wording"},"pending":null}"#,
        ),
        (
            "\u{00c9}ARLY returns",
            r#"{"decision":{"kind":"clarify","reason":"wording"},"pending":null}"#,
        ),
        (
            "use early returns here, please.",
            r#"{"decision":{"kind":"clarify","reason":"wording"},"pending":null}"#,
        ),
        (
            "here, use early returns.",
            r#"{"decision":{"current":[],"kind":"accepted","remembered":[{"setStyle":{"scope":{"project":{"repo":{"name":"X"}}},"value":"earlyReturns"}}]},"pending":null}"#,
        ),
        (
            "in this project, check migrations.",
            r#"{"decision":{"current":[],"kind":"accepted","remembered":[{"addReview":{"check":"migrations","scope":{"project":{"repo":{"name":"X"}}}}}]},"pending":null}"#,
        ),
        (
            "in y, use early returns.",
            r#"{"decision":{"current":[],"kind":"accepted","remembered":[{"setStyle":{"scope":{"project":{"repo":{"name":"Y"}}},"value":"earlyReturns"}}]},"pending":null}"#,
        ),
        (
            "in all my projects, you may push.",
            r#"{"decision":{"kind":"clarify","reason":"repository"},"pending":null}"#,
        ),
        (
            "here, you may push in y.",
            r#"{"decision":{"kind":"clarify","reason":"scope"},"pending":null}"#,
        ),
        (
            "here , you may push this change.",
            r#"{"decision":{"current":[{"action":"push","authorized":true,"change":"c1","intent":"permit","repository":"X"}],"kind":"accepted","remembered":[]},"pending":null}"#,
        ),
        (
            "you may push this change here.",
            r#"{"decision":{"current":[{"action":"push","authorized":true,"change":"c1","intent":"permit","repository":"X"}],"kind":"accepted","remembered":[]},"pending":null}"#,
        ),
        (
            "in repo y , you may push this change.",
            r#"{"decision":{"kind":"clarify","reason":"change"},"pending":null}"#,
        ),
        (
            "you may push in this repo this change.",
            r#"{"decision":{"kind":"clarify","reason":"wording"},"pending":null}"#,
        ),
        (
            "use early returns. check migrations.",
            r#"{"decision":{"kind":"clarify","reason":"scope"},"pending":null}"#,
        ),
        (
            "only here",
            r#"{"decision":{"kind":"clarify","reason":"wording"},"pending":null}"#,
        ),
        (
            "here",
            r#"{"decision":{"kind":"clarify","reason":"wording"},"pending":null}"#,
        ),
        (
            "all my projects",
            r#"{"decision":{"kind":"clarify","reason":"wording"},"pending":null}"#,
        ),
        (
            "only all my projects",
            r#"{"decision":{"kind":"clarify","reason":"wording"},"pending":null}"#,
        ),
        (
            "globally",
            r#"{"decision":{"kind":"clarify","reason":"wording"},"pending":null}"#,
        ),
        (
            "in y",
            r#"{"decision":{"kind":"clarify","reason":"wording"},"pending":null}"#,
        ),
        (
            "in repo y",
            r#"{"decision":{"kind":"clarify","reason":"wording"},"pending":null}"#,
        ),
        (
            "in z",
            r#"{"decision":{"kind":"clarify","reason":"wording"},"pending":null}"#,
        ),
        (
            "in all repositories",
            r#"{"decision":{"kind":"clarify","reason":"wording"},"pending":null}"#,
        ),
        (
            "in every project",
            r#"{"decision":{"kind":"clarify","reason":"wording"},"pending":null}"#,
        ),
        (
            "yes",
            r#"{"decision":{"kind":"clarify","reason":"wording"},"pending":null}"#,
        ),
        (
            "use early returns here",
            r#"{"decision":{"current":[],"kind":"accepted","remembered":[{"setStyle":{"scope":{"project":{"repo":{"name":"X"}}},"value":"earlyReturns"}}]},"pending":null}"#,
        ),
        (
            "check error paths in this repository.",
            r#"{"decision":{"current":[],"kind":"accepted","remembered":[{"addReview":{"check":"errorPaths","scope":{"project":{"repo":{"name":"X"}}}}}]},"pending":null}"#,
        ),
    ];
    const WITHOUT_CHANGE: &[(&str, &str)] = &[
        (
            "you may push this change.",
            r#"{"decision":{"kind":"clarify","reason":"change"},"pending":null}"#,
        ),
        (
            "you may push for this change.",
            r#"{"decision":{"kind":"clarify","reason":"change"},"pending":null}"#,
        ),
        (
            "don't push this change.",
            r#"{"decision":{"kind":"clarify","reason":"change"},"pending":null}"#,
        ),
        (
            "commit this change.",
            r#"{"decision":{"kind":"clarify","reason":"change"},"pending":null}"#,
        ),
        (
            "push and commit this change.",
            r#"{"decision":{"kind":"clarify","reason":"change"},"pending":null}"#,
        ),
        (
            "commit and push for this change.",
            r#"{"decision":{"kind":"clarify","reason":"change"},"pending":null}"#,
        ),
        (
            "you may push this change. you may not push this change.",
            r#"{"decision":{"kind":"clarify","reason":"change"},"pending":null}"#,
        ),
        (
            "here , you may push this change.",
            r#"{"decision":{"kind":"clarify","reason":"change"},"pending":null}"#,
        ),
        (
            "you may push this change here.",
            r#"{"decision":{"kind":"clarify","reason":"change"},"pending":null}"#,
        ),
        (
            "in repo y , you may push this change.",
            r#"{"decision":{"kind":"clarify","reason":"change"},"pending":null}"#,
        ),
        (
            "you may push in this repo this change.",
            r#"{"decision":{"kind":"clarify","reason":"wording"},"pending":null}"#,
        ),
    ];
    const UNDER_DENIED_PUSH: &[(&str, &str)] = &[
        (
            "you may push this change.",
            r#"{"decision":{"kind":"clarify","reason":"denied"},"pending":null}"#,
        ),
        (
            "you may push for this change.",
            r#"{"decision":{"kind":"clarify","reason":"denied"},"pending":null}"#,
        ),
        (
            "don't push this change.",
            r#"{"decision":{"current":[{"action":"push","authorized":false,"change":"c1","intent":"prohibit","repository":"X"}],"kind":"accepted","remembered":[]},"pending":null}"#,
        ),
        (
            "push and commit this change.",
            r#"{"decision":{"kind":"clarify","reason":"denied"},"pending":null}"#,
        ),
        (
            "commit and push for this change.",
            r#"{"decision":{"kind":"clarify","reason":"denied"},"pending":null}"#,
        ),
        (
            "you may push this change. you may not push this change.",
            r#"{"decision":{"kind":"clarify","reason":"denied"},"pending":null}"#,
        ),
        (
            "here , you may push this change.",
            r#"{"decision":{"kind":"clarify","reason":"denied"},"pending":null}"#,
        ),
        (
            "you may push this change here.",
            r#"{"decision":{"kind":"clarify","reason":"denied"},"pending":null}"#,
        ),
        (
            "in repo y , you may push this change.",
            r#"{"decision":{"kind":"clarify","reason":"change"},"pending":null}"#,
        ),
        (
            "you may push in this repo this change.",
            r#"{"decision":{"kind":"clarify","reason":"wording"},"pending":null}"#,
        ),
    ];
    const ANSWERING_SCOPE: &[(&str, &str)] = &[
        (
            "finish up",
            r#"{"decision":{"kind":"clarify","reason":"action"},"pending":null}"#,
        ),
        (
            "",
            r#"{"decision":{"kind":"clarify","reason":"wording"},"pending":null}"#,
        ),
        (
            "   ",
            r#"{"decision":{"kind":"clarify","reason":"wording"},"pending":null}"#,
        ),
        (
            "\u{00c9}ARLY returns",
            r#"{"decision":{"kind":"clarify","reason":"wording"},"pending":null}"#,
        ),
        (
            "only here",
            r#"{"decision":{"current":[],"kind":"accepted","remembered":[{"setStyle":{"scope":{"project":{"repo":{"name":"X"}}},"value":"earlyReturns"}}]},"pending":null}"#,
        ),
        (
            "here",
            r#"{"decision":{"current":[],"kind":"accepted","remembered":[{"setStyle":{"scope":{"project":{"repo":{"name":"X"}}},"value":"earlyReturns"}}]},"pending":null}"#,
        ),
        (
            "all my projects",
            r#"{"decision":{"current":[],"kind":"accepted","remembered":[{"setStyle":{"scope":"general","value":"earlyReturns"}}]},"pending":null}"#,
        ),
        (
            "only all my projects",
            r#"{"decision":{"current":[],"kind":"accepted","remembered":[{"setStyle":{"scope":"general","value":"earlyReturns"}}]},"pending":null}"#,
        ),
        (
            "globally",
            r#"{"decision":{"current":[],"kind":"accepted","remembered":[{"setStyle":{"scope":"general","value":"earlyReturns"}}]},"pending":null}"#,
        ),
        (
            "in y",
            r#"{"decision":{"kind":"choose_scope","question":"Only in X, or in all your projects?","repository":"X"},"pending":{"repo":{"name":"X"},"setting":{"style":{"value":"earlyReturns"}}}}"#,
        ),
        (
            "in repo y",
            r#"{"decision":{"kind":"choose_scope","question":"Only in X, or in all your projects?","repository":"X"},"pending":{"repo":{"name":"X"},"setting":{"style":{"value":"earlyReturns"}}}}"#,
        ),
        (
            "in z",
            r#"{"decision":{"kind":"clarify","reason":"wording"},"pending":null}"#,
        ),
        (
            "in all repositories",
            r#"{"decision":{"current":[],"kind":"accepted","remembered":[{"setStyle":{"scope":"general","value":"earlyReturns"}}]},"pending":null}"#,
        ),
        (
            "in every project",
            r#"{"decision":{"current":[],"kind":"accepted","remembered":[{"setStyle":{"scope":"general","value":"earlyReturns"}}]},"pending":null}"#,
        ),
        (
            "yes",
            r#"{"decision":{"kind":"clarify","reason":"wording"},"pending":null}"#,
        ),
        (
            "use early returns here",
            r#"{"decision":{"current":[],"kind":"accepted","remembered":[{"setStyle":{"scope":{"project":{"repo":{"name":"X"}}},"value":"earlyReturns"}}]},"pending":null}"#,
        ),
    ];

    fn lean_request(
        text: &str,
        change: Option<&str>,
        events: &str,
        pending: Option<&str>,
    ) -> Value {
        json!({
            "repository": "X",
            "known": ["Y", "y2", "X"],
            "change": change,
            "direct": true,
            "text": text,
            "pending": pending.map(|p| serde_json::from_str::<Value>(p).unwrap()),
            "styles": ["guard clauses", "Early Returns", ""],
            "checks": ["logging", "migrations"],
            "events": serde_json::from_str::<Value>(events).unwrap(),
        })
    }

    fn check_table(
        table: &[(&str, &str)],
        change: Option<&str>,
        events: &str,
        pending: Option<&str>,
    ) {
        for (text, want) in table {
            let got =
                profile::respond(&lean_request(text, change, events, pending)).expect("accepted");
            let want: Value = serde_json::from_str(want).unwrap();
            assert_eq!(got["decision"], want["decision"], "decision for {text:?}");
            assert_eq!(got["pending"], want["pending"], "pending for {text:?}");
        }
    }

    #[test]
    fn lean_decisions_for_fresh_profile() {
        check_table(FRESH, Some("c1"), "[]", None);
    }

    #[test]
    fn lean_decisions_without_change_id() {
        check_table(WITHOUT_CHANGE, None, "[]", None);
    }

    #[test]
    fn lean_decisions_under_standing_denial() {
        check_table(UNDER_DENIED_PUSH, Some("c1"), DENY_PUSH, None);
    }

    #[test]
    fn lean_decisions_answering_scope_question() {
        check_table(ANSWERING_SCOPE, Some("c1"), "[]", Some(PENDING_STYLE));
    }

    #[test]
    fn lean_view_orders_checks_and_layers_style() {
        let events = r#"[{"setStyle":{"scope":"general","value":"nested"}},
            {"addReview":{"scope":"general","check":"migrations"}},
            {"addReview":{"scope":{"project":{"repo":{"name":"Y"}}},"check":"errorPaths"}},
            {"addReview":{"scope":{"project":{"repo":{"name":"X"}}},"check":"errorPaths"}},
            {"setStyle":{"scope":{"project":{"repo":{"name":"X"}}},"value":{"named":{"term":"guard clauses"}}}},
            {"permission":{"repo":{"name":"X"},"action":"commit","status":"granted"}}]"#;
        let events: Value = serde_json::from_str(events).unwrap();
        let view = |repo: &str| {
            profile::respond(
                &json!({"repository": repo, "known": [], "change": null, "direct": true,
                "text": null, "pending": null, "styles": [], "checks": [], "events": events}),
            )
            .unwrap()
        };
        assert_eq!(
            view("X"),
            json!({"profile": {"commit": "granted", "push": "unspecified",
            "repository": "X", "review_checks": ["migrations", "error paths"], "style": "guard clauses"}})
        );
        assert_eq!(
            view("Y"),
            json!({"profile": {"commit": "unspecified", "push": "unspecified",
            "repository": "Y", "review_checks": ["migrations", "error paths"], "style": "nested conditionals"}})
        );
        assert_eq!(
            view("Z"),
            json!({"profile": {"commit": "unspecified", "push": "unspecified",
            "repository": "Z", "review_checks": ["migrations"], "style": "nested conditionals"}})
        );
        // A stored event without its required `value` member is rejected like the Lean decoder.
        let mut bad = lean_request("use early returns.", None, "[]", None);
        bad["events"] = json!([{"setStyle": {"scope": "general"}}]);
        assert!(profile::respond(&bad).is_none());
    }

    fn store() -> rusqlite::Connection {
        sqlite::open(std::path::Path::new(""), OpenMode::InMemory, "default").expect("open")
    }

    fn turn(text: &str, source: Source) -> TurnRequest {
        TurnRequest::new("X", text, source)
    }

    #[test]
    fn journal_resolves_scope_question_across_turns() {
        let mut c = store();
        let first = profile::interpret_turn(
            &mut c,
            "owner",
            "conv",
            "t1",
            &turn("use early returns.", Source::Direct),
        )
        .unwrap();
        assert_eq!(first["decision"]["kind"], "choose_scope");
        assert_eq!(first["profile"]["style"], Value::Null);
        // Another conversation does not see the pending question.
        let other = profile::interpret_turn(
            &mut c,
            "owner",
            "conv2",
            "t1",
            &turn("here", Source::Direct),
        )
        .unwrap();
        assert_eq!(
            other["decision"],
            json!({"kind": "clarify", "reason": "wording"})
        );
        let answer =
            profile::interpret_turn(&mut c, "owner", "conv", "t2", &turn("here", Source::Direct))
                .unwrap();
        assert_eq!(answer["decision"]["kind"], "accepted");
        assert_eq!(answer["profile"]["style"], "early returns");
        assert_eq!(
            profile::profile(&c, "owner", "X").unwrap()["style"],
            "early returns"
        );
        assert_eq!(
            profile::profile(&c, "other", "X").unwrap()["style"],
            Value::Null
        );
    }

    #[test]
    fn unspecified_stays_distinct_from_denied() {
        let mut c = store();
        let r = profile::interpret_turn(
            &mut c,
            "owner",
            "conv",
            "t1",
            &turn("never push here.", Source::Direct),
        )
        .unwrap();
        assert_eq!(r["profile"]["push"], "denied");
        assert_eq!(r["profile"]["commit"], "unspecified");
        let view = profile::profile(&c, "owner", "X").unwrap();
        assert_eq!(
            (view["push"].as_str(), view["commit"].as_str()),
            (Some("denied"), Some("unspecified"))
        );
        // A one-change request cannot override a standing denial.
        let mut once = turn("push this change.", Source::Direct);
        once.change = Some("c1".into());
        let r = profile::interpret_turn(&mut c, "owner", "conv", "t2", &once).unwrap();
        assert_eq!(
            r["decision"],
            json!({"kind": "clarify", "reason": "denied"})
        );
    }

    #[test]
    fn reported_text_never_changes_authority() {
        let mut c = store();
        let r = profile::interpret(
            &mut c,
            "owner",
            "conv",
            "t1",
            "X",
            "you may push here.",
            false,
        )
        .unwrap();
        assert_eq!(r["decision"], json!({"kind": "reported"}));
        assert_eq!(r["profile"]["push"], "unspecified");
        let r = profile::interpret(
            &mut c,
            "owner",
            "conv",
            "t2",
            "X",
            "i was told you may push here.",
            true,
        )
        .unwrap();
        assert_eq!(r["decision"], json!({"kind": "reported"}));
        let r = profile::interpret(
            &mut c,
            "owner",
            "conv",
            "t3",
            "X",
            "you may push here.",
            true,
        )
        .unwrap();
        assert_eq!(r["profile"]["push"], "granted");
    }

    #[test]
    fn replay_is_idempotent_and_detects_conflicting_reuse() {
        let mut c = store();
        let mut once = turn("push this change.", Source::Direct);
        once.change = Some("c1".into());
        let first = profile::interpret_turn(&mut c, "owner", "conv", "t1", &once).unwrap();
        assert_eq!(first["duplicate"], false);
        assert_eq!(first["decision"]["current"][0]["authorized"], true);
        // A retry never reissues the one-change authorization.
        let again = profile::interpret_turn(&mut c, "owner", "conv", "t1", &once).unwrap();
        assert_eq!(
            again,
            json!({"duplicate": true, "decision": {"kind": "duplicate"}})
        );
        once.change = Some("c2".into());
        let err = profile::interpret_turn(&mut c, "owner", "conv", "t1", &once).unwrap_err();
        assert_eq!(err.class, ErrorClass::Invalid);
        assert_eq!(err.message, "turn_id already used for different input");
        // The same turn identity under another owner is independent.
        once.change = Some("c1".into());
        let fresh = profile::interpret_turn(&mut c, "other", "conv", "t1", &once).unwrap();
        assert_eq!(fresh["duplicate"], false);
    }

    #[test]
    fn ignore_unrecognized_does_not_journal() {
        let mut c = store();
        let mut chatter = turn("hello world.", Source::Direct);
        chatter.ignore_unrecognized = true;
        let r = profile::interpret_turn(&mut c, "owner", "conv", "t1", &chatter).unwrap();
        assert_eq!(
            r["decision"],
            json!({"kind": "clarify", "reason": "wording"})
        );
        // Nothing was stored, so the turn id is still free for different input.
        let r = profile::interpret_turn(
            &mut c,
            "owner",
            "conv",
            "t1",
            &turn("you may push here.", Source::Direct),
        )
        .unwrap();
        assert_eq!(r["duplicate"], false);
        assert_eq!(r["profile"]["push"], "granted");
    }

    #[test]
    fn request_hash_matches_python_digest() {
        let mut request = TurnRequest::new(
            "r\u{eb}po",
            "use early returns \u{2014} here.",
            Source::Direct,
        );
        request.known = vec!["\u{3a9}mega".into()];
        request.checks = vec!["logging".into()];
        // sha256 of the canonical request, as computed by the Python 0.3 `_digest`.
        assert_eq!(
            profile::request_hash(&request).unwrap(),
            "6c4f8ef42546df08c5240be25adacf32cb83ef2046f17986ad145ca6a9bab308"
        );
    }

    #[test]
    fn rejects_invalid_turn_arguments() {
        let mut c = store();
        let message = |e: taskmem::domain::StoreError| (e.class, e.message);
        let blank = profile::interpret_turn(
            &mut c,
            "owner",
            "conv",
            "t1",
            &turn(" \t\u{1f}", Source::Direct),
        )
        .unwrap_err();
        assert_eq!(
            message(blank),
            (
                ErrorClass::Invalid,
                "text must be nonempty text up to 64000 characters, without NUL".into()
            )
        );
        let nul = profile::interpret_turn(
            &mut c,
            "owner",
            "conv",
            "t1",
            &turn("use\0", Source::Direct),
        )
        .unwrap_err();
        assert_eq!(nul.class, ErrorClass::Invalid);
        let long = "t".repeat(201);
        let err = profile::interpret_turn(
            &mut c,
            "owner",
            "conv",
            &long,
            &turn("here", Source::Direct),
        )
        .unwrap_err();
        assert_eq!(
            err.message,
            "turn_id must be nonempty text up to 200 characters, without NUL"
        );
        // 200 code points of a multibyte character is still accepted.
        let wide = "\u{e9}".repeat(200);
        profile::interpret_turn(
            &mut c,
            "owner",
            "conv",
            &wide,
            &turn("here", Source::Direct),
        )
        .unwrap();
    }

    #[test]
    fn corrupt_journal_is_a_record_error() {
        let c = store();
        c.execute(
            "INSERT INTO profile_turns(owner,conversation,turn_id,request_hash,events,pending) VALUES('owner','conv','t1','h','not json',NULL)",
            [],
        )
        .unwrap();
        assert_eq!(
            profile::profile(&c, "owner", "X").unwrap_err().class,
            ErrorClass::Record
        );
        c.execute(
            "UPDATE profile_turns SET events='[{\"setStyle\":{\"scope\":\"general\"}}]'",
            [],
        )
        .unwrap();
        assert_eq!(
            profile::profile(&c, "owner", "X").unwrap_err().class,
            ErrorClass::Record
        );
    }
}

#[cfg(unix)]
mod attached_lcode {
    use serde_json::{Value, json};
    use std::{
        fs,
        path::{Path, PathBuf},
        process::Command,
        time::{Duration, Instant},
    };
    use taskmem::domain::{ErrorClass, EventKind};
    use taskmem::features::digest::json_digest;
    use taskmem::harness::attached::{self, Candidate, ReaderConfig, RetrieveRequest};
    use taskmem::storage::events;
    use taskmem::storage::io::sqlite::{self, OpenMode};

    const NS: &str = "default";

    /// A fake `lcode` that serves `<thread>.jsonl` exports and `threads.json` from its directory.
    /// With a `hang` file present, a full read starts a grandchild that outlives a kill of the shell
    /// alone, and records its PID in `sleeper`.
    const SCRIPT: &str = r#"#!/bin/sh
dir=$(dirname "$0")
case "$1" in
  probe) exit 0 ;;
  threads) cat "$dir/threads.json" ;;
  read)
    echo "$*" >> "$dir/calls"
    if [ -f "$dir/hang" ] && [ "$4" != "--head" ]; then
      sleep 30 &
      echo $! > "$dir/sleeper"
      wait
    fi
    cat "$dir/$2.jsonl" ;;
  *) exit 2 ;;
esac
"#;

    struct Fixture {
        _tmp: tempfile::TempDir,
        dir: PathBuf,
        root: PathBuf,
        config: ReaderConfig,
        store: rusqlite::Connection,
    }

    fn checkout(parent: &Path, name: &str) -> PathBuf {
        let path = parent.join(name);
        fs::create_dir_all(&path).unwrap();
        let ok = Command::new("git")
            .args(["init", "-q"])
            .arg(&path)
            .env_remove("GIT_DIR")
            .env_remove("GIT_WORK_TREE")
            .status()
            .unwrap()
            .success();
        assert!(ok, "git init");
        path.canonicalize().unwrap()
    }

    fn fixture() -> Fixture {
        use std::os::unix::fs::PermissionsExt;
        let tmp = tempfile::tempdir().unwrap();
        let dir = tmp.path().canonicalize().unwrap().join("bin");
        fs::create_dir_all(&dir).unwrap();
        let program = dir.join("lcode");
        fs::write(&program, SCRIPT).unwrap();
        fs::set_permissions(&program, fs::Permissions::from_mode(0o755)).unwrap();
        // Another test's fork may briefly hold the new file open for writing (ETXTBSY).
        let start = Instant::now();
        while Command::new(&program).arg("probe").status().is_err() {
            assert!(
                start.elapsed() < Duration::from_secs(10),
                "fake lcode never became runnable"
            );
            std::thread::sleep(Duration::from_millis(20));
        }
        let root = checkout(tmp.path(), "repo");
        Fixture {
            config: ReaderConfig::default().with_program(&program),
            _tmp: tmp,
            dir,
            root,
            store: sqlite::open(Path::new(""), OpenMode::InMemory, NS).unwrap(),
        }
    }

    fn message(id: &str, kind: &str, text: &str) -> Value {
        json!({"id": id, "kind": kind, "text": text})
    }

    /// Write an export as sorted-key compact JSON lines and return its size in bytes.
    fn export(f: &Fixture, workspace: &Path, thread: &str, rows: &[Value]) -> u64 {
        let header = json!({"format": "lcode-messages-v1", "thread": thread,
            "workspace": workspace.to_str().unwrap()});
        let mut body = String::new();
        for row in std::iter::once(&header).chain(rows) {
            body.push_str(&serde_json::to_string(row).unwrap());
            body.push('\n');
        }
        fs::write(f.dir.join(format!("{thread}.jsonl")), &body).unwrap();
        body.len() as u64
    }

    fn attach(f: &mut Fixture, thread: &str, granularity: Option<&str>) -> Value {
        let (root, config) = (f.root.clone(), f.config.clone());
        attached::attach_lcode(&mut f.store, NS, &root, thread, granularity, &config).unwrap()
    }

    fn search(
        f: &Fixture,
        thread: &str,
        query: &str,
        limit: i64,
        budget: i64,
        mode: Option<&str>,
    ) -> Value {
        let mut request = RetrieveRequest::new(query, limit, budget, Some(thread));
        request.granularity = mode;
        attached::retrieve(&f.store, NS, &request, &f.config).unwrap()
    }

    fn cap_fixture(f: &Fixture) -> u64 {
        export(
            f,
            &f.root,
            "synthetic-cap",
            &[
                message("m00000", "user_message", "Prefix copperquill."),
                message("m00001", "assistant_message", "Final jasperneedle."),
            ],
        )
    }

    /// Python keeps the first binding silently (INSERT OR IGNORE); Rust reports the conflict.
    #[test]
    fn attaching_from_a_second_workspace_conflicts() {
        let mut f = fixture();
        export(
            &f,
            &f.root,
            "t-shared",
            &[message("m1", "user_message", "hi")],
        );
        attach(&mut f, "t-shared", None);
        let other = checkout(f._tmp.path(), "other");
        export(
            &f,
            &other,
            "t-shared",
            &[message("m1", "user_message", "hi")],
        );
        let config = f.config.clone();
        let err = attached::attach_lcode(&mut f.store, NS, &other, "t-shared", None, &config)
            .unwrap_err();
        assert_eq!(err.class, ErrorClass::Conflict);
        // The original binding still serves its workspace.
        export(
            &f,
            &f.root,
            "t-shared",
            &[message("m1", "user_message", "hi")],
        );
        let found = search(&f, "t-shared", "hi", 4, 2000, None);
        assert_eq!(found["matches"][0]["item_id"], "m1");
    }

    /// Python reads the thread listing without a size limit; Rust applies the export cap to it.
    #[test]
    fn thread_listing_counts_against_the_byte_cap() {
        let f = fixture();
        let root = f.root.clone();
        let rows: Vec<Value> = (0..20)
            .map(|i| {
                json!({"thread_id": format!("t-{i}"), "last_output_at": i,
                "status": "idle", "workspace": root.to_str().unwrap()})
            })
            .collect();
        let body = Value::Array(rows).to_string();
        fs::write(f.dir.join("threads.json"), &body).unwrap();
        // Passes are a few minutes apart so the once-a-minute throttle stays out of the way.
        let pass = |f: &mut Fixture, cap: u64, now: i64| {
            let config = f.config.clone().with_max_bytes(cap);
            attached::lcode_replies(&mut f.store, NS, &root, now, &config, &mut |_, _, _| {
                Ok(true)
            })
            .unwrap()
        };
        let mut f = f;
        let len = body.len() as u64;
        let at_cap = pass(&mut f, len, 1_000_000);
        assert!(at_cap.get("skipped").is_none(), "{at_cap}");
        let over = pass(&mut f, len - 1, 2_000_000);
        assert_eq!(over["saved"], 0);
        assert_eq!(over["skipped"], "The lcode thread list is unavailable.");
    }

    #[test]
    fn export_cap_counts_every_byte() {
        let mut f = fixture();
        let limit = cap_fixture(&f);
        f.config = f.config.clone().with_max_bytes(limit);
        attach(&mut f, "synthetic-cap", None);
        let found = search(&f, "synthetic-cap", "jasperneedle", 4, 2000, None);
        assert_eq!(found["retrieval"]["method"], "source_bm25");
        assert_eq!(found["matches"][0]["item_id"], "m00001");

        f.config = f.config.clone().with_max_bytes(limit - 1);
        let refused = search(&f, "synthetic-cap", "jasperneedle", 4, 2000, None);
        assert_eq!(
            refused,
            json!({
            "text": "Original lcode messages are unavailable for this task.", "chars": 54,
            "budget_chars": 2000, "matches": [], "truncated": false,
            "retrieval": {"method": "source_unavailable", "thread_id": "synthetic-cap"}})
        );
        let short = search(&f, "synthetic-cap", "jasperneedle", 4, 8, None);
        assert_eq!(
            (short["text"].as_str(), short["truncated"].as_bool()),
            (Some("Original"), Some(true))
        );

        let (root, config) = (f.root.clone(), f.config.clone());
        let err = attached::attach_lcode(&mut f.store, NS, &root, "synthetic-cap", None, &config)
            .unwrap_err();
        assert_eq!(err.class, ErrorClass::Io);
    }

    #[test]
    fn invalid_cap_fails_before_launching_the_reader() {
        let mut f = fixture();
        cap_fixture(&f);
        for raw in [
            "",
            "0",
            "-5",
            "12abc",
            " 12",
            "+12",
            "99999999999999999999",
            "\u{0661}",
        ] {
            let config =
                ReaderConfig::from_setting(Some(raw.as_ref())).with_program(f.dir.join("lcode"));
            let err = attached::attach_lcode(
                &mut f.store,
                NS,
                &f.root.clone(),
                "synthetic-cap",
                None,
                &config,
            )
            .unwrap_err();
            assert_eq!(err.class, ErrorClass::Invalid, "{raw:?}");
            assert!(
                raw.is_empty() || !err.message.contains(raw),
                "{raw:?} echoed"
            );
        }
        assert!(!f.dir.join("calls").exists(), "the reader ran");
        assert_eq!(
            ReaderConfig::from_setting(Some("7".as_ref()))
                .max_bytes()
                .unwrap(),
            7
        );
        assert_eq!(
            ReaderConfig::from_setting(None).max_bytes().unwrap(),
            attached::DEFAULT_MAX_BYTES
        );
    }

    #[test]
    fn deadline_kills_the_whole_process_group() {
        let mut f = fixture();
        cap_fixture(&f);
        attach(&mut f, "synthetic-cap", None);
        fs::write(f.dir.join("hang"), "").unwrap();
        f.config.export_timeout = Duration::from_secs(2);
        let start = Instant::now();
        let out = search(&f, "synthetic-cap", "jasperneedle", 1, 2000, None);
        assert_eq!(out["retrieval"]["method"], "source_unavailable");
        assert!(start.elapsed() < Duration::from_secs(10));
        let pid = fs::read_to_string(f.dir.join("sleeper")).unwrap();
        let proc = PathBuf::from(format!("/proc/{}", pid.trim()));
        let start = Instant::now();
        while proc.exists() {
            let state = fs::read_to_string(proc.join("stat")).unwrap_or_default();
            if state.split(") ").nth(1).is_some_and(|s| s.starts_with('Z')) {
                break;
            }
            assert!(
                start.elapsed() < Duration::from_secs(5),
                "grandchild survived"
            );
            std::thread::sleep(Duration::from_millis(20));
        }
    }

    fn long_report() -> String {
        (1..30)
            .map(|i| {
                if i % 3 != 0 {
                    format!(
                        "Step {i} tuned the copperquill gasket and logged widget drift {}.",
                        i * 7
                    )
                } else {
                    format!("Paragraph {i} ends here!\n\nThe jasperneedle valve stayed calm")
                }
            })
            .collect::<Vec<_>>()
            .join(" ")
            + " finalword"
    }

    fn oracle_messages() -> Vec<Value> {
        vec![
            message(
                "m00000",
                "user_message",
                "Please tune the copperquill gasket.",
            ),
            message("m00001", "assistant_message", &long_report()),
            message("m00002", "user_message", "  \n "),
            message("m00003", "tool_call", "ignored copperquill"),
            message(
                "m00004",
                "user_message",
                "Did the jasperneedle valve drift?",
            ),
            message(
                "m00005",
                "assistant_message",
                "The jasperneedle valve held steady at drift 0.",
            ),
        ]
    }

    /// Digests of the Python 0.3 `Conversation.search` results for the same snapshot.
    #[test]
    fn search_matches_python_reference() {
        assert_eq!(
            attached::passage_ranges(&long_report()),
            [
                (0, 338),
                (338, 715),
                (715, 1097),
                (1097, 1481),
                (1481, 1849)
            ]
        );
        let mut f = fixture();
        export(&f, &f.root.clone(), "synthetic-thread", &oracle_messages());
        attach(&mut f, "synthetic-thread", None);
        let cases = [
            (
                "messages",
                "copperquill gasket drift",
                3,
                2000,
                "61c5ea9616b86229142b60e2929dc16373b75fbd39bcee302dd640ede6571a99",
            ),
            (
                "messages",
                "jasperneedle",
                1,
                300,
                "9fc9d8a6b3b1f8ac694b220cd6968b92244b2f95c5c5249ac28293033c75bedb",
            ),
            (
                "passages",
                "jasperneedle valve calm",
                2,
                1500,
                "3fe5dcc9f758c384f7ffecb8ccfb1c0ce82ff9dd846d0fa6f86c6d19f072433e",
            ),
            (
                "passages",
                "widget drift 98",
                3,
                900,
                "b8f33dfcbabbb0eccb6a137a773944abaad81f558e835adf41223c3c2e6c9292",
            ),
            (
                "timeline",
                "jasperneedle",
                2,
                400,
                "2bfa541b91fefad0c8d5cbc5cdac12b12ddaa2d0119b51f928f3676132e3c7b4",
            ),
            (
                "timeline",
                "drift",
                3,
                90,
                "30dba8a06944d29123346554e2aecc9e4c563a1876c6dea76a9191a713d593e5",
            ),
            (
                "messages",
                "nothingmatches",
                2,
                500,
                "f6751d3a4737605fdd95f2b4f69cbe0448000dabe3af79fe8211771f9ceff9ef",
            ),
            (
                "messages",
                "gasket",
                2,
                10,
                "84b5a17cb1b38f6df8308d1fb360720e29e31f68f8465b73dca7be1b460ca189",
            ),
        ];
        for (mode, query, limit, budget, want) in cases {
            let got = search(&f, "synthetic-thread", query, limit, budget, Some(mode));
            assert_eq!(json_digest(&got).unwrap(), want, "{mode} {query}: {got}");
        }
        let status = attached::task_status(
            &f.store,
            NS,
            "synthetic-thread",
            "status",
            2,
            600,
            &f.config,
        )
        .unwrap();
        assert_eq!(
            json_digest(&status).unwrap(),
            "12145067a3001b9e3a08c6fdf9651012c544ff9934c5d4a95aa2448ec9ecb194",
            "{status}"
        );
        let mid = search(
            &f,
            "synthetic-thread",
            "jasperneedle valve calm",
            2,
            1500,
            Some("passages"),
        );
        assert_eq!(
            (
                &mid["matches"][0]["offset"],
                &mid["matches"][0]["source_chars"]
            ),
            (&json!(1481), &json!(1849))
        );
    }

    #[test]
    fn status_questions_follow_the_reference_patterns() {
        let yes = [
            "so",
            "Sooo are we done?",
            "are we finished",
            "status",
            "Updates",
            "any update",
            "project statuss",
            "how's it going",
            "how is the task going",
            "where are we",
            "where do we stand",
            "what's the status",
            "what is our progress",
            "What is latest",
        ];
        let no = [
            "status of the build",
            "so what",
            "how is it",
            "the status",
            "status_",
            "_status",
            // Python casefolds without NFKC, so fullwidth letters stay distinct.
            "ｓｔａｔｕｓ",
        ];
        for q in yes {
            assert!(attached::status_question(q), "{q}");
        }
        for q in no {
            assert!(!attached::status_question(q), "{q}");
        }
    }

    #[test]
    fn latest_check_is_the_newest_unchanged_report() {
        let c = |position, recorded: &str, visible: &str| Candidate {
            position,
            recorded: recorded.into(),
            visible: visible.into(),
        };
        assert_eq!(attached::latest_check(&[]), None);
        assert_eq!(
            attached::latest_check(&[c(1, "a", "a"), c(5, "b", "x"), c(3, "c", "c")]),
            Some(3)
        );
        assert_eq!(attached::latest_check(&[c(2, "a", "b")]), None);
    }

    const REPORT: &str =
        "Progress: frobnicator compiled. Blocker: flaky widget test. Next: rerun the suite.";

    fn task(f: &mut Fixture) {
        export(
            f,
            &f.root.clone(),
            "synthetic-task",
            &[
                message("m00000", "user_message", "Please build the frobnicator."),
                message("m00001", "assistant_message", REPORT),
                json!({"id": "m00002", "kind": "user_message", "text": "status", "active": true}),
            ],
        );
        attach(f, "synthetic-task", Some("passages"));
    }

    fn check(
        f: &mut Fixture,
        item: &str,
        progress: &str,
        blocker: Option<&str>,
    ) -> taskmem::domain::StoreResult<Value> {
        let config = f.config.clone();
        attached::record_task_check(
            &mut f.store,
            NS,
            "synthetic-task",
            item,
            progress,
            blocker,
            None,
            &config,
        )
    }

    #[test]
    fn checks_bind_to_verbatim_assistant_reports() {
        let mut f = fixture();
        assert_eq!(
            attached::attach_lcode(
                &mut f.store,
                NS,
                &f.root.clone(),
                "x",
                Some("timeline"),
                &f.config.clone()
            )
            .unwrap_err()
            .message,
            "Source search must use messages or passages"
        );
        task(&mut f);
        let recorded = check(
            &mut f,
            "m00001",
            "frobnicator compiled",
            Some("flaky widget test"),
        )
        .unwrap();
        assert_eq!(recorded["source_sha256"], attached::fingerprint(REPORT));
        check(
            &mut f,
            "m00001",
            "frobnicator compiled",
            Some("flaky widget test"),
        )
        .unwrap();
        let invalid = |r: taskmem::domain::StoreResult<Value>| {
            let e = r.unwrap_err();
            assert_eq!(e.class, ErrorClass::Invalid);
            e.message
        };
        assert_eq!(
            invalid(check(&mut f, "m00001", "frobnicator compiled", None)),
            "This source already carries a different check"
        );
        assert_eq!(
            invalid(check(&mut f, "m00001", "frobnicator shipped", None)),
            "Each supplied excerpt must occur verbatim in the original report"
        );
        assert_eq!(
            invalid(check(&mut f, "m00000", "frobnicator", None)),
            "A task check requires a completed assistant report"
        );
        assert_eq!(
            invalid(check(&mut f, "m09999", "frobnicator", None)),
            "Source is absent or ambiguous in this thread snapshot"
        );

        let status = attached::task_status(
            &f.store,
            NS,
            "synthetic-task",
            "how is it going",
            3,
            500,
            &f.config,
        )
        .unwrap();
        assert_eq!(status["retrieval"]["method"], "recorded_check");
        assert_eq!(
            status["matches"][0]["text"],
            "progress: frobnicator compiled\nblocker: flaky widget test"
        );
        // The newest prompt equals the status question, so the sole binding answers it implicitly.
        let implicit = attached::retrieve(
            &f.store,
            NS,
            &RetrieveRequest::new("Status", 3, 500, None),
            &f.config,
        )
        .unwrap();
        assert_eq!(implicit["retrieval"]["method"], "recorded_check");

        let detached = attached::detach_lcode(&f.store, NS, "synthetic-task").unwrap();
        assert_eq!(
            detached,
            json!({"thread_id": "synthetic-task", "detached": true})
        );
        assert!(
            events::checks(&f.store, NS, "synthetic-task")
                .unwrap()
                .is_empty()
        );
        let gone = attached::retrieve(
            &f.store,
            NS,
            &RetrieveRequest::new("x", 1, 100, Some("synthetic-task")),
            &f.config,
        );
        assert_eq!(invalid(gone), "Thread is not attached to this repository");
        assert_eq!(
            attached::detach_lcode(&f.store, NS, "synthetic-task").unwrap()["detached"],
            false
        );
    }

    #[test]
    fn source_reads_page_through_an_original() {
        let mut f = fixture();
        task(&mut f);
        let read = |item: &str, offset, budget| {
            attached::read_task_source(
                &f.store,
                NS,
                "synthetic-task",
                item,
                offset,
                budget,
                &f.config,
            )
        };
        let first = read("m00001", 0, 10).unwrap();
        assert_eq!(
            (first["text"].as_str(), &first["next_offset"]),
            (Some("Progress: "), &json!(10))
        );
        assert_eq!(first["source_chars"], REPORT.chars().count());
        let reference = first["ref"].as_str().unwrap().to_owned();
        assert!(reference.starts_with('@') && reference.len() == 21);
        let last = read(&reference, 72, 1000).unwrap();
        assert_eq!(
            (last["text"].as_str(), &last["next_offset"]),
            (Some("the suite."), &Value::Null)
        );
        assert_eq!(read("m00001", 82, 5).unwrap()["text"], "");
        assert_eq!(
            read("m00001", 83, 5).unwrap_err().message,
            "Source offset is past the end"
        );
        assert_eq!(
            read("m00001", 0, 0).unwrap_err().message,
            "budget_chars must be an integer between 1 and 100000"
        );
    }

    #[test]
    fn notes_join_the_search_and_bindings_are_scoped() {
        let mut f = fixture();
        task(&mut f);
        let note = events::Note {
            text: "Synthetic calibration note for the frobnicator.".into(),
            kind: EventKind::Note,
            key: None,
            source: Some("synthetic".into()),
            tags: vec![],
            pin: false,
            event_time: None,
            idempotency_key: None,
        };
        let seq = events::admit(&mut f.store, NS, &note, 1.0)
            .unwrap()
            .event
            .seq;
        let found = search(&f, "synthetic-task", "calibration", 2, 1000, None);
        assert_eq!(
            found["matches"][0],
            json!({"origin": "note", "seq": seq,
            "text": note.text, "excerpt_truncated": false, "offset": 0, "end_offset": 47, "source_chars": 47})
        );
        let mut request = RetrieveRequest::new("calibration", 2, 1000, Some("synthetic-task"));
        let excluded = [seq];
        request.exclude_notes = &excluded;
        assert_eq!(
            attached::retrieve(&f.store, NS, &request, &f.config).unwrap()["matches"],
            json!([])
        );

        // A second binding makes an implicit thread ambiguous.
        cap_fixture(&f);
        attach(&mut f, "synthetic-cap", None);
        let ask = attached::retrieve(
            &f.store,
            NS,
            &RetrieveRequest::new("anything", 1, 10, None),
            &f.config,
        )
        .unwrap();
        assert_eq!(ask["retrieval"]["method"], "thread_required");
        assert_eq!(
            ask["available_threads"],
            json!(["synthetic-cap", "synthetic-task"])
        );
        assert_eq!(ask["text"], "Select the");

        // A thread whose workspace is another checkout is refused.
        let other = checkout(f._tmp.path(), "other");
        export(&f, &other, "synthetic-elsewhere", &[]);
        let (root, config) = (f.root.clone(), f.config.clone());
        let err = attached::attach_lcode(
            &mut f.store,
            NS,
            &root,
            "synthetic-elsewhere",
            None,
            &config,
        )
        .unwrap_err();
        assert_eq!(
            err.message,
            "lcode thread workspace differs from the attached repository"
        );
        let err = attached::attach_lcode(&mut f.store, NS, &root, "-x", None, &config).unwrap_err();
        assert_eq!(err.message, "Invalid thread ID");
    }

    fn handoff(label: &str) -> String {
        format!("  Handoff {label}: {}\n", "synthetic detail ".repeat(14))
    }

    #[test]
    fn reply_pass_marks_turns_already_captured_by_a_deliberate_write() {
        let mut f = fixture();
        let root = f.root.clone();
        let deliberate = events::Note {
            text: "Verified the shipment was delivered.".into(),
            kind: EventKind::Observation,
            key: None,
            source: None,
            tags: vec![],
            pin: false,
            event_time: Some(1.into()),
            idempotency_key: None,
        };
        events::admit(&mut f.store, NS, &deliberate, 880.0).unwrap();
        events::admit(&mut f.store, "other", &deliberate, 1000.0).unwrap();
        let mut automatic = deliberate.clone();
        automatic.kind = EventKind::Note;
        automatic.tags = vec!["auto".into(), "handoff".into()];
        events::admit(&mut f.store, NS, &automatic, 1000.0).unwrap();

        let threads = [("covered", 1_000_000), ("uncovered", 1_000_001)];
        for (thread, _) in threads {
            export(
                &f,
                &root,
                thread,
                &[json!({
                    "id":"response","run":"r1","kind":"assistant_message","text":handoff(thread)
                })],
            );
        }
        let listing: Vec<_> = threads
            .into_iter()
            .map(|(thread, at)| {
                json!({
                    "thread_id":thread,"last_output_at":at,"status":"idle","workspace":root
                })
            })
            .collect();
        fs::write(f.dir.join("threads.json"), json!(listing).to_string()).unwrap();
        let mut saved = Vec::new();
        let mut save = |thread: &str, _: &str, _: &str| {
            saved.push(thread.to_owned());
            Ok(true)
        };
        let before = 1_010_000;
        let first =
            attached::lcode_replies(&mut f.store, NS, &root, before, &f.config, &mut save).unwrap();
        assert_eq!(first, json!({"saved":1,"changed_threads":2}));
        let next = attached::lcode_replies(
            &mut f.store,
            NS,
            &root,
            before + 61_000,
            &f.config,
            &mut save,
        )
        .unwrap();
        assert_eq!(next, json!({"saved":0,"changed_threads":0}));
        assert_eq!(saved, ["uncovered"]);
    }

    #[test]
    fn reply_pass_saves_new_final_replies_once() {
        let mut f = fixture();
        let other = checkout(f._tmp.path(), "other");
        let root = f.root.clone();
        let entry = |name: &str, at: i64, status: &str, workspace: &Path| json!({"thread_id": name, "last_output_at": at, "status": status, "workspace": workspace.to_str().unwrap()});
        let mut child = entry("t-child", 9000, "idle", &root);
        child["parent"] = json!("t-a");
        let bin = f.dir.clone();
        let listing = |entries: Vec<Value>| {
            fs::write(bin.join("threads.json"), Value::Array(entries).to_string()).unwrap()
        };
        listing(vec![
            entry("t-a", 1000, "idle", &root),
            entry("t-b", 2000, "idle", &root),
            entry("t-c", 3000, "running", &root),
            entry("t-x", 5000, "idle", &other),
            child,
        ]);
        let run = |id: &str, run: &str, kind: &str, text: &str| json!({"id": id, "run": run, "kind": kind, "text": text});
        export(
            &f,
            &root,
            "t-b",
            &[
                run("b1", "r1", "user_message", "go"),
                run("b2", "r1", "assistant_message", &handoff("b")),
            ],
        );
        export(
            &f,
            &root,
            "t-c",
            &[
                run("c1", "r1", "assistant_message", &handoff("c-first")),
                json!({"id": "c2", "run": "r2", "kind": "user_message", "text": "more", "active": true}),
            ],
        );
        let mut saved: Vec<(String, String, String)> = Vec::new();
        let pass = |f: &mut Fixture, now: i64, saved: &mut Vec<(String, String, String)>| {
            let config = f.config.clone();
            attached::lcode_replies(&mut f.store, NS, &root, now, &config, &mut |t, i, x| {
                let new = !saved.iter().any(|s| s.1 == i);
                if new {
                    saved.push((t.into(), i.into(), x.into()));
                }
                Ok(new)
            })
            .unwrap()
        };
        let t0 = 10_000_000;
        assert_eq!(
            pass(&mut f, t0, &mut saved),
            json!({"saved": 2, "changed_threads": 3})
        );
        let first: Vec<_> = saved.iter().map(|s| (s.0.as_str(), s.1.as_str())).collect();
        assert_eq!(first, [("t-c", "c1"), ("t-b", "b2")]);
        assert_eq!(saved[0].2, handoff("c-first").trim());
        assert_eq!(
            pass(&mut f, t0 + 1000, &mut saved)["skipped"],
            "A pass over this repository ran less than a minute ago."
        );
        assert_eq!(
            pass(&mut f, t0 + 61_000, &mut saved),
            json!({"saved": 0, "changed_threads": 0})
        );

        listing(vec![
            entry("t-a", 4000, "idle", &root),
            entry("t-b", 2000, "idle", &root),
            entry("t-c", 3000, "idle", &root),
            entry("t-d", 3500, "idle", &root),
        ]);
        export(
            &f,
            &root,
            "t-a",
            &[run("a1", "r1", "assistant_message", "short")],
        );
        export(
            &f,
            &root,
            "t-c",
            &[
                run("c1", "r1", "assistant_message", &handoff("c-first")),
                run("c2", "r2", "user_message", "more"),
                run("c3", "r2", "assistant_message", &handoff("c-second")),
            ],
        );
        let out = pass(&mut f, t0 + 122_000, &mut saved);
        assert_eq!(
            out,
            json!({"saved": 1, "changed_threads": 3, "unreadable": 1})
        );
        assert_eq!(saved.last().map(|s| s.1.as_str()), Some("c3"));
        // The unreadable thread stays unmarked, so the next pass tries it again.
        let out = pass(&mut f, t0 + 183_000, &mut saved);
        assert_eq!(
            out,
            json!({"saved": 0, "changed_threads": 1, "unreadable": 1})
        );
    }

    #[test]
    fn final_reply_skips_unfinished_runs() {
        let rows = [
            json!({"id": "1", "run": "a", "kind": "assistant_message", "text": " first "}),
            json!({"id": "2", "run": "b", "kind": "assistant_message", "text": "second", "active": 1}),
        ];
        assert_eq!(
            attached::final_reply(&rows, false),
            Some((json!("1"), "first".into()))
        );
        assert_eq!(attached::final_reply(&rows[..1], true), None);
        assert_eq!(attached::final_reply(&[], false), None);
    }
}
