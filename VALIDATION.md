# TaskMem verification

## TaskMem 0.3.0 release, 20 November 2026

Twenty-eight fresh, ephemeral Codex sessions ran with GPT-6.1 Terra at high reasoning effort and the installed TaskMem stdio MCP. Each handoff writer received a revised decision, a scoped exception, a numeric setting and a sibling-repository distractor. An independent reader received only its questions. It had to cite a sequence and a verbatim source quote for each answer and abstain on an undocumented approver.

| Cohort | Cited facts | Correct abstentions | Writers succeeding on their first call |
|---|---:|---:|---:|
| Eight diagnostic handoffs | 24/24 | 8/8 | 0/8 |
| Four new handoffs after the MCP schema fix | 12/12 | 4/4 | 4/4 |

All eight diagnostic writers first submitted an unsupported note kind and then supplied a key for an unkeyed note. The release advertises the six supported kinds and explains when the key field applies. All four confirmation writers stored their decision in one call. Each reader used three reads. The confirmation cohort uses distinct topics and values with the same handoff structure. It measures one model under explicit memory instructions.

Four additional readers searched previously unused public SWE-agent histories through TaskMem MCP. Each reader correctly returned the line count and original viewer header for its first-open question. Three readers initially guessed the thread ID incorrectly and recovered within the three-call budget. The TaskMem search and source expansion were real. A local fixture served the original messages in lcode export format. The earlier **7/10** first-open result used a one-call budget and different histories. [Per-session answers, tool errors and citations](validation/fresh-sessions-v0.3.0.json) · [Handoff runner](benchmarks/fresh_handoffs.py) · [First-open runner](benchmarks/fresh_first_open.py)

The integrated suite passed **191 tests**. The independent event-log auditor accepted **4,288** sound-policy outcomes on 134 typed queries. An installed wheel opened an upstream 0.2.0 database on the same Unicode encoder, reproduced its historical pin and kept a redacted current value absent. Changing the Python Unicode data version triggered the existing encoder mismatch check. All 33 proof-project files and both v0.8 manuscript files matched the theory checkout. The suite used cached native programs, one CPU, a 768 MiB memory cap and zero swap.

## Chronological recall, 20 November 2026

The revised agent replay answered **24/24** factual questions with supporting quotes, up from **23/24**, using the same **39 retrieval calls**. The agent again abstained on all three additional questions about undocumented deployment dates. We kept the 18 answers reached in the first two calls and reran the final choice and reader for **all six** outstanding factual questions and all three controls. These are previously inspected questions. [Recorded actions, quotes and paired comparisons](validation/chronological-recall.json)

The recovered Statick answer was **46 lines**. A later failed edit also displayed 46, so the value alone could not establish what the agent saw when it first opened the file. Given the two earlier search results, a fresh planner chose a chronological literal search for `[File: /statick/statick_tool/args.py (`. The reader cited the file viewer’s original response, item 5. The other five outstanding factual questions used a read of a previously retrieved source.

We also compared one search per question across **ten first-open events** in the six public trajectories. The selection included each distinct path whose first standard file-viewer header immediately followed an explicit command to open that file. Passage search produced **4/10** answers with a verbatim quote from the original viewer response. A question-only planner with chronological search available produced **7/10** at the same four-source, 2,000-character limit. One correct passage result regressed. Early mentions can fill the four available slots. This is why the harness offers chronological search as a fallback. On four synthetic checks, both arms identified two completed events and abstained on two unsupported questions.

All 165 tests passed with one CPU, a 768 MiB memory limit and zero swap. The installed CLI and a fresh MCP server produced identical excerpts on the saved lcode export and expanded the first citation to the same original text. Live lcode history reads timed out during this check. The queued refresh subsequently completed. In the active lcode thread, timeline recall returned a live excerpt under reference `@849050ac7a009145cd5a`, and reading the original at the reported offsets reproduced it exactly.

To reproduce the retrieved text and audit the citations, run the offline replay with the same trajectory directories as below. It checks all 27 coding and deployment-date traces plus both arms of the ten public first-open questions. [Offline replay](examples/agent_evidence_replay.py)

```sh
python -m examples.agent_evidence_replay "$coding_row_directory" "$deployment_control_directory" --timeline
```

## Agent follow-up on incomplete evidence, 20 November 2026

On 24 factual questions from six public coding sessions, Codex gave **15 correct answers with supporting quotes on the first search** and **23 after bounded follow-up**. All three questions about undocumented deployment dates ended in abstentions. These small sets had already been used for retrieval evaluation. The figures measure this agent and these trajectories. [Questions, actions, answers and citations](validation/agent-evidence-followup.json)

| Supported answers | First search | After a rewritten search | After reading one original source |
| --- | ---: | ---: | ---: |
| Nanopub, NumPy Financial, PyViCare | 6/12 | 8/12 | 12/12 |
| NetworkX, conda-devenv, Statick | 9/12 | 10/12 | 11/12 |

We retained each answer unless the reader returned `UNKNOWN`. For abstentions, a fresh question-only planner generated one alternate query for whole-message search. If the reader still abstained, a planner chose one previously retrieved source and a starting offset. Each action had a budget of 2,000 characters. The 24 factual questions used 39 retrieval actions in total. The first group reused its previous first-pass results. The second group ran through fresh Codex sessions. Each reader batch contained at most one question per project. We checked quotations against the returned text and accepted equivalent units when the source supplied them. The remaining miss was the line count of Statick’s `args.py` when first opened. The reader abstained.

The two project questions about global and repository-specific style used the frozen lcode transcript with later turns excluded. A fresh planner saw the questions alone. The local harness masked source IDs and replaced most words, including both style names, with opaque identifiers for the reader. After a rewritten search, the reader proposed both expected values. Its Y citation described a hypothetical, and its X quotation joined two nonadjacent pieces of the table. Searching for each proposed value surfaced the original worked example. Independent readers then returned **early returns in Y** and **nested conditionals in X**, each with a verbatim row from the annotated original message. This targeted agent experiment has a larger evidence budget than the fixed reader’s **25/30** project score.

The installed MCP server now gives the full source length in `source_chars` alongside each factual excerpt’s offsets. Its instructions describe how to verify a candidate value in the original setting. A fresh installed client checked the final character of a 1,708-character original using these fields. All 164 tests passed with the test dependencies installed. The runs used one CPU, a 768 MiB memory ceiling and zero swap. The previously built native engine was available and no Lean compilation ran.

The offline replay below verifies the cumulative evidence and cited text at each stage for all 27 public questions. It uses the pinned trajectory files and recorded agent actions. [Replay implementation](examples/agent_evidence_replay.py) · [Public trajectories](https://huggingface.co/datasets/nebius/SWE-agent-trajectories)

```sh
python -m examples.agent_evidence_replay "$coding_row_directory" "$deployment_control_directory"
```

## Hill climbing factual recall, 20 November 2026

With the installed passage selector, the local reader answered **25/30** project questions exactly with the same four source slots and 2,000 characters including citations. The previous passage policy answered 23/30. It recovered issue **801** and gave **494 MiB** in the expected form. All 23 previously correct answers stayed correct. Mean token F1 moved from 78.1% to 83.3%, and both policies retrieved the relevant prior update on all seven chronological check-ins. The 30 questions were used for tuning. [Trial scores, paired changes, sampled-ID digests and resource receipt](validation/recall-hill-climb.json)

| Final confirmation, disjoint from policy selection | Exact, previous → selected | Annotated evidence, previous → selected |
| --- | ---: | ---: |
| SQuAD long-paragraph questions | 526 → 526 of 768 | 643 → 646 of 768 |
| LoCoMo dialogue questions | 47 → 47 of 464 | 179 → 179 of 464 |
| Coding questions across three additional projects | 3 → 3 of 12 | 2 → 2 of 12 |

For SQuAD, six previously incorrect answers became exact and six previously exact answers regressed. For coding questions, evidence requires the labelled excerpt from the labelled original item; other items may independently contain the same answer. The frozen confirmation coding questions used Nanopub, NumPy Financial and PyViCare. A separate diagnostic set used NetworkX, conda-devenv and Statick. Both policies scored 4/12 exact and retrieved 9/12 annotated excerpts on that set. The limited coding scores and tied confirmation answer counts constrain any claim about general reliability. [Coding questions, anchors and trajectory digests](validation/hill-climb-coding-questions.json) · [Original coding trajectories](https://huggingface.co/datasets/nebius/SWE-agent-trajectories)

In a separate blinded confirmation, Codex (GPT-6.1 Terra, high) answered **6/12** coding questions correctly with a verified citation under each policy. With the previous policy it gave one wrong answer and abstained five times. With the selected policy it abstained six times. The wrong answer used the line count of a file *before* the requested edit. We checked each quote against the cited excerpt and accepted independently corroborating sources. Each arm ran once across four fresh sessions with three questions per session. This sample does not establish a change in the reader's error rate.

Five project questions still fail with the fixed reader. For the Git revision, combined-paper length and v0.7 page number, the selected excerpt from the annotated source already contains an accepted answer string. For the global and repository-specific style questions, neither expected phrase appears in the returned evidence. The latter two are failures when searching the example in a conversation. They do not test the separate structured profile lookup for stored preferences.

We ran 148 development configurations, counting controls and configurations with identical outcomes. They covered phrase and proximity queries, term frequency, passage boundaries and overlap, filtering, combining message and passage rankings, excerpt order, context expansion, and a local quantized cross-encoder. Unrestricted phrase ranking reached 24/30 but lost a labelled coding excerpt. Moving the first-ranked excerpt to the end reached 24/30 but reduced exact answers on an independent 192-question SQuAD comparison from 125 to 120. The selected rule only considers adjacent content words as phrases when the original shortlist includes a long source. It keeps the original ranked list when both searches select the same source IDs. When membership changes, it keeps the original passage range for shared sources before applying the character budget. The packaged implementation uses SQLite and requires no model weights. [Search implementation](taskmem/conversation.py) · [Cross-encoder tested](https://huggingface.co/cross-encoder/ms-marco-MiniLM-L6-v2)

The separate dialogue and paragraph samples used the existing question ordering. Batch 0 had already been used in earlier work. Batch 1 was diagnostic during this search. The final confirmation combines batches 2 through 5, with disjoint question IDs. The first 192-question confirmation batch was inspected before extending the run through batch 5; the candidate stayed fixed throughout. In that first batch it returned one fewer exact answer and two more labelled spans. The confirmation extension peaked at 206 MiB and the final implementation replay peaked at 212 MiB. Both used one CPU with a 768 MiB hard limit and zero swap. No Lean compilation was needed. [Evaluator](examples/passage_holdout.py) · [SQuAD data](https://rajpurkar.github.io/SQuAD-explorer/) · [LoCoMo data](https://github.com/snap-research/locomo)

All 164 tests passed. The installed selector matched the measured implementation byte for byte and passed a query where the two policies choose different sources. Through the installed MCP server, a citation expanded to its original text, a saved progress check survived reopening, and a second repository refused the first repository's citation.

To reproduce the project result, run the command below for `unigram_passages` and `passages`. To reproduce the public comparisons, repeat each corpus for batches 2 through 5. The coding comparator reads the six public rows as `row-OFFSET.json` in the Hugging Face datasets-server rows format and verifies their trajectory hashes.

```sh
python -m examples.source_accuracy "$snapshot" "$reader" "$namespace" passages
python -m examples.passage_holdout squad "$reader" "$squad_dev_v1_1_json" --phrases --batch 2
python -m examples.passage_holdout locomo "$reader" "$locomo_json" --phrases --batch 2
python -m examples.passage_holdout coding "$reader" "$coding_row_directory"
```

## Factual recall with passage search, 20 November 2026

On this project's 30 frozen factual questions, ranking passages produced **23 exact answers**, compared with **18** using whole-message ranking. Seven answers became correct and two previously correct answers became wrong. Both methods supplied the relevant prior update for all seven status prompts. The reader, sources, four-source limit and 2,000-character limit including citations were identical. We used these questions to choose the passage size and short-message cutoff, so the five-answer gain is a development result. [Per-case scores, citations and runtime verification](validation/passage-accuracy.json)

| Same local extractive reader | Whole messages | Passages |
| --- | ---: | ---: |
| Project exact answers | 18/30 | 23/30 |
| Project mean token F1 | 69.6% | 78.1% |
| Separate LoCoMo questions, exact answers | 14/120 | 14/120 |
| LoCoMo questions with all annotated turns in full | 45/120 | 45/120 |
| Long SQuAD paragraphs, exact answers | 121/192 | 121/192 |
| SQuAD questions with an annotated answer span in its original paragraph and position | 171/192 | 164/192 |

Eight of the original twelve project misses included the annotated source ID. Returning a relevant passage recovered the lexical timing result near the end of its source. The misses also include reading and answer-format errors. For example, the reader returned “494 MiB charged to the verification service” for the expected “494 MiB”. The fixed rubric scored that response as an exact-match miss. Passage search also lost the previously correct v0.7 page number and lcode issue number.

The LoCoMo sample comprised eight single-turn and four multi-turn questions per conversation, chosen by hash after excluding all 240 questions from our earlier evaluation. In SQuAD v1.1 development data, each article's original paragraphs formed its archive. Four questions per article were selected by hashing question IDs from paragraphs longer than 650 characters. The index contained only source text. Annotated answer offsets were used exclusively for scoring. The local reader was fine-tuned on SQuAD. These public comparisons test this retrieval change with a fixed reader. [Evaluator](examples/passage_holdout.py) · [LoCoMo data](https://github.com/snap-research/locomo) · [Stanford Question Answering Dataset](https://rajpurkar.github.io/SQuAD-explorer/)

On the nine public coding probes described below, one passage search yielded four of six factual answers with a qualifying citation for Codex and three for Claude. Each also gave the correct Polish IBAN length from a later assistant message. The rubric required the original bug report for that question. Both readers abstained on all three undocumented deployment dates. In a separate blinded run, each received both the passage and whole-message results for each question and an explicit instruction to cite the original report for attribution. Both then answered five of six facts with qualifying citations, with three of three correct abstentions. This verification run used up to twice the retrieval budget and changed the reader instruction. The DVC search count was still missing. Scoring accepts the explicit unit in “28 characters” for the correct length of 28. [Reader outputs and prompt hashes](validation/passage-accuracy.json)

We enabled passage search on this project thread. Other attachments retain whole-message search unless configured. An MCP caller can request the alternate method for any single factual recall. Two fresh installed MCP processes verified the selection across reopen, expanded the returned timing excerpt from original character offsets 1395 to 1708, and recovered a marked status check. A different repository refused the citation. All 163 tests passed.

From the TaskMem root, use the reader and project snapshot documented below. The public comparators validate the input digests.

```sh
python -m examples.source_accuracy "$snapshot" "$reader" "$namespace" passages
python -m examples.passage_holdout locomo "$reader" "$locomo_json"
python -m examples.passage_holdout squad "$reader" "$squad_dev_v1_1_json"
```

## Source-backed recall and task status

TaskMem now reads completed messages from an explicitly attached lcode thread and includes a stable citation in its evidence budget. We reran the same 30 factual questions and seven chronological status prompts on the frozen project snapshot. The five original notes, 120 conversation messages, question rubric and local reader were held fixed. Each request could return up to four sources in 2,000 characters. [Per-question scores, returned references and input digests](validation/source-backed-reliability.json)

| Frozen project measure | Previous default | Source-backed default |
| --- | ---: | ---: |
| Exact factual answers | 6/30 | 18/30 |
| Mean factual token F1 | 22.2% | 69.6% |
| Status prompts returning an annotated prior progress passage | 1/7 | 7/7 |

The status replay used only messages preceding each check-in. It exercised the recent-message fallback because those historical runs had no marked reports. On factual recall, adding original messages removed a source-coverage constraint. Twelve factual answers still missed exact match. The earlier full-transcript BM25 experiment reached 20/30 and the same reader reached 23/30 with the reference message supplied directly. Those comparisons leave room to improve both excerpt selection and reading. To reproduce the new project measurement with the snapshot and reader described below, run `python -m examples.source_accuracy SNAPSHOT_DIRECTORY READER_DIRECTORY NAMESPACE` from the repository root.

### Codex and Claude on independent public coding sessions

We selected three row offsets from public SWE-agent trajectories in advance, then wrote two factual probes for each selected session and asked for one undocumented production deployment time per session. The projects were Lexicon, DVC and Faker. Neither reader received the expected answers or used tools. Each fresh harness invocation answered three independent questions about different projects using only their respective TaskMem excerpts. A factual answer counted when its value was correct and the supplied excerpt at the cited ID supported it. An abstention required `UNKNOWN` and a null source. These are nine retrospectively labelled probes across three projects. [Frozen packet generator](examples/swe_reader_replay.py) · [Original trajectories](https://huggingface.co/datasets/nebius/SWE-agent-trajectories)

| Reader | Correct cited facts, one search | Correct abstentions on undocumented dates |
| --- | ---: | ---: |
| Codex, GPT-6.1 Terra | 5/6 | 3/3 |
| Claude Code, Sonnet 5.5 | 5/6 | 3/3 |

Both readers abstained on the number of DVC search matches because the first packet lacked the count. In an exploratory follow-up, each reader received one additional four-source, 2,000-character packet for each abstention. Claude recovered the search output containing 15 matches. Codex continued to abstain. Both continued to abstain on all three dates. The follow-up search strings had been generated from an earlier version of the packet labels. The primary scores above use identical final packets with budgeted citations. [Outputs, citations, packet hashes and scoring decisions](validation/source-backed-reliability.json)

### Source identity and restart checks

Two installed TaskMem MCP processes opened successively in the attached repository. The first resolved a compact citation back to an original item and recorded a verbatim progress excerpt. Both ordinary status and wake in the second process selected that record. A process in a different repository refused access to the item. A fresh native Codex session discovered one TaskMem server with 21 tools.

The compiled Lean selector returns the highest source position among visible candidates with matching recorded and current digests. Reordering persisted records preserves the result when the eligible positions are the same. Python supplies the scoped candidates and computes the digests. A marked assistant report attests to its original wording. Establishing the reported work succeeded also requires checking the underlying test, command or artifact. The TaskMem suite passed all 160 tests, including restart, changed and removed sources, bounded excerpts, repository isolation and conflicting retries. All 33 packaged proof project files matched the theory checkout. The lcode CLI passed type checking and the focused test of its message export. [Selector and theorems](taskmem/formal/CausalMemory/TaskStatus.lean) · [Integration tests](tests/test_conversation.py)

## Answer accuracy on an lcode project and on LoCoMo

On the working memory project's lcode history, automatic recall plus a fixed local reader gave 6 exact answers to 30 factual questions from the five saved TaskMem evidence notes. When all 120 nonempty conversation messages were indexed, the same reader and retrieval budget gave 18 exact answers. These questions cover the paper, proof runs, harness setup, runtime behavior and retrieval experiments, six per topic. The questions, accepted aliases and reference message for each were recorded before running the reader. They are retrospective probes of one project. [Question rubric](validation/lcode-accuracy-questions.json) · [Project results](validation/lcode-answer-accuracy.json)

| Source and retrieval | Exact answers | Mean token F1 |
| --- | ---: | ---: |
| Saved notes, automatic | 6/30 | 22.2% |
| Saved notes, lexical | 6/30 | 22.2% |
| Saved notes, BM25 | 4/30 | 15.6% |
| Full conversation, automatic | 18/30 | 67.9% |
| Full conversation, lexical | 17/30 | 64.5% |
| Full conversation, BM25 | 20/30 | 73.2% |
| Directly supplied reference message | 23/30 | 83.5% |

The five saved notes contained an annotated supporting passage for 11 of the 30 facts. Each method delivered such a passage on all 11. Automatic recall plus the reader got five of these 11 answers exactly right. A sixth exact answer was the number six, which also occurred in unrelated material. The 30-question score measures free-text evidence recall. The typed profile API answers standing-permission questions separately. Automatic recall selected hybrid in both archives. The saved archive had two prior feedback entries and the transcript replay started with zero. Project probe answers supplied no feedback.

There were seven actual short status questions in the same conversation, including “How is it going?” and “So? Are we finished?”. The chronological replay scored each using only messages preceding that prompt. With identical limits, automatic recall delivered the annotated progress passage on 1/7, lexical on 0/7, BM25 on 0/7 and the four newest messages on 7/7. This measures evidence for the requested status. The historical Codex replies were outside the scoring protocol. The rubric lists the accepted excerpts and covers every matching prompt in the frozen conversation.

| LoCoMo retrieval | Exact answers, all 240 | Mean token F1 | Exact answers, held-out 120 |
| --- | ---: | ---: | ---: |
| Automatic | 26 | 22.4% | 10 |
| Lexical | 25 | 22.1% | 9 |
| BM25 | 24 | 21.4% | 7 |
| Directly supplied cited turns | 52 | 44.1% | 23 |

The public replay reused the 240 independently annotated questions and scoring order in the evidence experiment below. The reader saw only the question and the text delivered by retrieval. Giving it the annotated turns directly bypassed retrieval and the context budget. An extractive reader can only copy a span, while some LoCoMo answers require inference, date conversion or combining sources. Of 80 multi-turn questions, automatic recall plus the reader answered one exactly, and the reader answered six exactly given the cited turns. The public per-question results were identical on a second run, and full-evidence hits matched the earlier receipt for each conversation and method. [LoCoMo answers and scoring data](validation/locomo-answer-accuracy.json) · [Original benchmark](https://github.com/snap-research/locomo/tree/3eb6f2c585f5e1699204e3c3bdf7adc5c28cb376)

### Measurement and reproduction

Every retrieval policy had four source slots and 2,000 characters including headings and source labels. The reader received the returned excerpts in order. The reader was quantized DistilBERT fine-tuned on SQuAD, running locally on one CPU with a 768 MiB memory limit and zero swap allowance. It used the highest summed start and end logits for a context span up to 30 tokens, with 384-token windows and 96 tokens of overlap. Published answers use SQuAD-style exact match and token F1. The project rubric accepts explicit aliases and preserves fractions and theorem numbers. These numbers describe this reader and workload. [Reader and weights](https://huggingface.co/Xenova/distilbert-base-cased-distilled-squad/tree/bdbb0a5e9c617c3c7ea9f3cbaf2be3ad871bcd7d) · [Evaluator](examples/answer_accuracy.py)

For the public run, download the pinned LoCoMo file using the command below. Place `onnx/model_quantized.onnx` as `model.onnx` and `tokenizer.json` from the pinned reader revision in a local directory. The evaluator checks all three digests. Run this from the TaskMem root, setting `reader_dir` to that directory.

```sh
uv run --no-project --python 3.13 --with onnxruntime==1.23.2 --with tokenizers==0.22.1 \
  python -m examples.answer_accuracy --reader "$reader_dir" locomo /tmp/locomo10.json
```

The project run used a read-only SQLite snapshot and a chronological lcode message export through the previous answer. Within the replay, adjacent messages were timestamped one second apart. Real elapsed times between turns were unavailable in the export. Both private inputs are kept locally in `~/.local/state/taskmem/accuracy-20261120/`. With the same reader, the `lcode` subcommand takes `thread.json`, `archive.sqlite3` and the snapshot’s repository namespace. The public reports contain scores and reference IDs.

## LoCoMo evidence retrieval

The evaluation used 5,882 dialogue turns from ten conversations in the public LoCoMo benchmark. Each conversation occupied a separate in-memory TaskMem database. The archive contained session dates, speakers, dialogue text and supplied image captions. Only questions served as queries. The benchmark's answers, summaries and evidence labels were excluded from the archive. [Dataset and annotation format](https://github.com/snap-research/locomo/tree/3eb6f2c585f5e1699204e3c3bdf7adc5c28cb376) · [Maharana et al., ACL 2024](https://snap-research.github.io/locomo/)

The deterministic sample selected 16 single-turn and eight multi-turn questions per conversation by hashing the conversation and question index. Across the release, 1,122 single-turn and 405 multi-turn questions were eligible. The evaluation excluded 446 adversarial questions, four without evidence, and nine with unresolved turn IDs. Each policy received the same four-turn limit and 2,000-character context budget, including headings. A complete hit required every distinct annotated turn in full. Oracle feedback was supplied for single-turn questions after all policies had returned their selections. This models access to verified sources during use. It does not measure answer generation or operational coding-agent performance.

| Policy | All evidence, first five conversations (120 questions) | All evidence, held-out five (120) | Any evidence (240) | All single-turn (160) | All multi-turn (80) |
| --- | ---: | ---: | ---: | ---: | ---: |
| Hybrid | 46 | 34 | 100 | 77 | 3 |
| Lexical | 47 | 36 | 104 | 80 | 3 |
| Feature distance | 12 | 10 | 31 | 22 | 0 |
| Automatic, uniform | 47 | 33 | 100 | 77 | 3 |
| Automatic, half decay | 47 | 33 | 100 | 77 | 3 |
| Automatic, previous source | 47 | 33 | 100 | 77 | 3 |
| SQLite BM25 | 50 | 36 | 105 | 85 | 1 |

The BM25 configuration was fixed before scoring the held-out conversations. TaskMem now exposes it as an explicit recall mode. On the held-out questions, BM25 alone succeeded on seven and uniform automatic recall alone succeeded on four. Fixed lexical recall tied BM25 on total complete hits in that split. Of the 80 multi-turn questions, 71 could fit all required evidence under both limits. The small paired differences and ten conversations support a workload-specific result. The results give little evidence for a general advantage from either adaptive option here.

All 157 tests passed in 105.1 seconds. The installed CLI, MCP server and store source matched this checkout. The public BM25 mode returned the same records and excerpts as the direct SQLite reference on all 240 queries.

Removing unused vector decoding from fixed lexical recall preserved every response on a 24-query replay of conversation 41 (663 source turns). The median time for the batch fell from 565 ms to 169 ms across five timed repetitions after warmup. The old and new implementations alternated execution order on the same in-memory archive and host. This timing is specific to that replay.

To reproduce the scores, download the pinned data outside the checkout and run the evaluator from the TaskMem root. It verifies the file digest and emits per-conversation counts. The optional `--split holdout` selects the last five conversation IDs in lexical order. [Evaluator](examples/locomo_retrieval.py) · [Per-conversation results](validation/locomo-retrieval.json)

```sh
curl -fL https://raw.githubusercontent.com/snap-research/locomo/3eb6f2c585f5e1699204e3c3bdf7adc5c28cb376/data/locomo10.json -o /tmp/locomo10.json
python3 -m examples.locomo_retrieval /tmp/locomo10.json
```

## v0.8 finite-model implementation, 19–20 November 2026

All 156 Python tests passed in 71.0 seconds with the native Lean executables and MCP SDK installed. Cases cover repository scope, database migration, transactional retries, four-bit Hamming codebooks, retained phase, overlapping covers, migration fibers, posterior regret and complementary evidence. The tabular decision evaluator matched exhaustive policy enumeration on 12 small models.

Two stdio sessions launched the installed TaskMem executable in a temporary Git checkout. They created, advanced, reopened and decoded a four-bit register. The reopened process preserved version 1, used the native rational midpoint to return 5/8 with error bound 1/8, and recognized a retried write. The installed catalogue exposed 42 operations across six families and 23 canonical Lean modules.

A fresh native Codex thread discovered one TaskMem server and 18 tools after scoping lcode’s duplicate declaration to Claude, ACP and Grok. The running lcode thread answered `wake`. Thread loadouts can be pinned, so these observations cover the inspected sessions. [lcode issue 801](https://github.com/lucasacoutinho/lcode/issues/801)

The source replay compiled the 23 modules and umbrella and audited 691 theorem declarations. The resumed checker verified source and compiled-object digests for the checkpointed modules. The audit allowed only propositional extensionality, classical choice and quotient soundness. The scoped interpretation cases passed. The packed-register proof check independently compiled its dependencies and audited 63 kernel and refinement theorem declarations. Lean used one CPU, a 1,536 MiB hard limit and zero swap. The largest recorded cgroup charge across replay attempts was 1,479,045,120 bytes. The final packed-register check peaked at 375,828,480 bytes.

`scripts/check-theory ../memory` compared all 32 packaged proof project files with the canonical checkout, along with the paper PDF, TeX and scoped engine inputs. The finite Python solvers and SQLite persistence have executable tests. The register refinement connects the native packed calculation to the real-valued paper decoder. Cursor declined the requested Fable 5.2 review under its weekly allowance.

## Installed streams and demand changes, 20 November 2026

The running lcode thread exposed 18 TaskMem tools and used the native multi-symbol register with a three-symbol alphabet. After four updates its age-one query returned the chronological symbols `[0,1]`, the rational value `44/75`, and metric error bound `1/25`. The integer payload occupied six bits. Lean checked both directions of the bounded word encoding, its geometric capacity formula, and its metric error bound for every admissible history. Exhaustive tests compared rational affine readouts to full histories, including reflected maps and short initial words.

Two fresh MCP processes launched with lcode's configured command reopened both a temporal statistic and the packed register. The two-event rolling sum returned `13/2` after `3, -1/2, 7`. Retrying the last event preserved its version. A fresh Codex thread discovered one TaskMem server with 18 tools and the `demand_context` option. The installed MCP evaluator selected hybrid under a previous-source context with two matching transitions. Older resident sessions retain the tool schema they negotiated at startup.

### Two-source demand experiment

Run `python -m examples.demand_shift` in the checkout. Each column gives missed sources out of 24 queries, scored before the target for that query is revealed. All policies share two source records, a one-source read limit and a 320-character budget. The adaptive policies use the same verified feedback. Fixed policies require no feedback.

| Target sequence | Fixed hybrid | Fixed lexical | Fixed metric | Uniform | Decay 1/2 | Previous source |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Always source 0 | 0 | 24 | 0 | 0 | 0 | 0 |
| Always source 1 | 24 | 0 | 24 | 1 | 1 | 1 |
| Source 1 for 12, then source 0 for 12 | 12 | 12 | 12 | 13 | 2 | 3 |
| Alternating 1, 0 | 12 | 12 | 12 | 24 | 24 | 3 |

Previous-source conditioning was designed after observing the alternating failure. These synthetic traces distinguish the mechanisms. The LoCoMo comparison above uses independently annotated conversational data. These runs do not measure quality on live coding-agent sessions.

## Demand-selected recall, 19 November 2026

All 72 tests passed with the native selector and MCP SDK. The compiled Lean
selector matched the Python fallback on all 27 triples of miss counts in
`{0,1,2}`. Lean checked `choose_minimizes` for arbitrary natural counts under
the WSL build limit of 1,536 MiB. The whole-source allocator matched exhaustive
subset enumeration on 100 deterministic small cases.

With the installed harness and a temporary repository, the lcode stdio
configuration exposed 11 MCP tools. After one labelled migration query, a
different query at the same limit retrieved the verified source. Startup
allocation consumed the recorded label, and the repository's commit and push
states remained unspecified. These fixtures exercise behavior at fixed budgets.
Accuracy on everyday repository work still needs measurement.

## Scoped memory, 18 November 2026

Full unittest discovery passed 61 tests with the native Lean engine and the optional MCP SDK installed, including real stdio calls. A fresh wheel installation built its own profile executable in an empty cache. Separate CLI processes recorded a standing grant in X, resumed a scope clarification, inherited the general style in Y, and emitted a one-change push decision while Y's standing push status stayed unspecified. Tests also covered concurrent retries and opening a schema-1 evidence database.

The two scoped modules and toolchain pin matched the v0.8 theory checkout byte-for-byte. The build checked the two persistence theorems and the allowed axioms for nine named Lean theorems. The WSL build used one CPU, a 1,536 MiB memory limit, and zero swap. These checks exercise temporary databases and an installed CLI. [Proofs and assumptions](docs/THEORY.md)

## Historical 0.1.0 validation, 15 November 2026

Validated on 15 November 2026. This report records observed implementation behavior,
not a benchmark of conversational recall.

The unit tests, wheel checks, and demo were repeated on the same date after
`revise`, `redact`, `scrub`, and `--no-create` were added, in the environment
listed below. The two Codex rows were observed before that change, at commit
`6090c2f`, and were not repeated; the MCP server module is unchanged since then.

## Results

| Check | Observed result |
| --- | --- |
| Full unittest discovery | **54 passed, 0 failures, 0 errors, 0 skips** in 14.100 seconds |
| Persistent store / fact / tree / race / correction tests | 27 passed |
| CLI and offline package-install tests | 13 passed |
| Real MCP SDK stdio tests | 4 passed, including the CLI-launched server |
| Feature / optimizer / metric tests | 10 passed |
| Wheel build without network or runtime dependencies | Passed |
| Wheel source-to-package comparison | All packaged Python and instruction files match release sources |
| Wheel installation into a disposable environment | Passed |
| Codex MCP configuration parsing | Passed with codex-cli 0.167.0-alpha.4 and command-line overrides; not repeated |
| Full Codex model session | **Blocked before session initialization** by the hosted runtime's read-only filesystem; not repeated |
| Synthetic functional demo | Passed; 11 source events, one active revised fact, three temporal views |

The full Codex attempt returned:

```text
Error: failed to initialize in-process app-server client: Read-only file system (os error 30)
```

This does not establish a successful end-to-end Codex model session. The package's
MCP behavior was exercised independently by a real SDK client over stdio, including
initialization, tool discovery, writes, retrieval, summaries, error handling, fresh
server reconnection, and namespace isolation. The installed Codex accepted the
server's command/argument configuration. No persistent user Codex configuration was
modified during validation.

## Evidence

- `validation/unit-tests.log`: complete original unittest console output.
- `validation/demo.json`: complete synthetic functional example.
- `validation/wheel-install.log`: offline wheel installation output.
- `validation/codex-config-check.log`: parsed stdio server configuration.
- `validation/codex-write-session.stderr.log`: the session startup failure.
- `docs/QA_NOTES.md`: independent test coverage and limitations.

Environment: Python 3.13.12; SQLite 3.50.4; official Python MCP SDK 1.30.0.
The core package itself has no third-party runtime dependency. The offline package
test also exercised installed code with Python site-packages excluded.

## Meaningful invariants checked

- A correction changes the active keyed fact while preserving its earlier event.
- Summaries covering a corrected fact are invalidated; original sources remain.
- `revise` and `redact` leave no copy of the earlier text in the database file,
  its write-ahead log, summaries, or the prototype index, and a retry of the
  original idempotent write does not restore it.
- A redaction during consolidation prevents publication of the index built from
  the earlier text.
- With creation disabled, a read of a missing database fails and writes nothing.
- A stale merge digest is rejected after a child summary or source status changes.
- Concurrent writers preserve unique namespace sequences; idempotent retries do
  not multiply source events.
- Tiny context budgets, including zero and one character, do not overflow.
- New sources make the prototype index stale, with complete exhaustive fallback.
- A source change during consolidation prevents publication of an outdated index.
- Indexed metric rankings match exhaustive rankings, including numerical tie cases.
- Exact source moments and cluster memberships are refreshed after optimizer replay.
- Temporal weight scaling survives extreme ages without erasing the complete view.

The prototype tests include 384 complete metric rankings compared with exhaustive
search and 1,152 capped searches whose certificates are checked when they claim
exactness. These are numerical invariant checks on small generated datasets.

## Corrections made during review

The CLI initially rejected a zero character budget; it now agrees with the core
contract. Indexed and fallback ranking initially used different floating-point
distance formulas; both now use the same Euclidean primitive and source-ID tie rule.
Temporal mass reporting now includes its normalization scale and reference time.
History retrieval is labeled separately from a stale active-source index.

## Limits retained

Generated prose summaries are unverified. Lexical hashes are not trained semantic
embeddings. A distance certificate does not certify answer correctness. Character
budgets exclude the JSON envelope and do not measure tokens. Source storage grows
with the history. Prototype search still loads and validates the full snapshot, so
fewer distance evaluations do not imply sublinear total query time. No recall or
runtime superiority over OptMem, e-means, or another memory system is claimed.

The [0.2.0 validation report](validation/0.2.0-REPORT.md) retains the typed evidence benchmark and its original limitations.
