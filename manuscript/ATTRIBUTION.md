# Source attribution

This project was assembled on 2026-11-26 from the TaskMem Python reference checkout at commit `8e6d12c` plus its uncommitted working tree. The `taskmem/manuscript/` tree and the latest paper revision were not yet committed, so the origin digests below identify the exact inputs. Copyright and license follow the repository's MIT [LICENSE](../LICENSE).

## Subsequent changes

The tables below record the initial import. The December 2026 revision adds `FoldedSampler.lean`, `FoldedPacking.lean`, `SelectionCertificate.lean`, the seven `Pair` modules for Theorem 4.13, their root imports, `examples/FoldedTables.lean`, `scripts/check_pair_minimum.py`, `scripts/check_pair_covers.py` and `scripts/check_pair_packing.py`. The revised `FullPairFibers.lean` and `TwoGeneratorCapacity.lean` extend the lower bound to arbitrary strides. `SimplexTotalVariation.lean` has a tactic formatting correction. The revision also updates the manuscript audit, paper, bibliography, PDF and validation records. [SHA256SUMS](SHA256SUMS) identifies the current files. The original digests remain below for provenance.

## Merge decisions

- `taskmem/formal/` supplies the `CausalMemory` library, the `interpret` executable, `lean-toolchain` and `lake-manifest.json`. All four Lean trees pinned the same toolchain, `leanprover/lean4:v4.34.1`.
- `taskmem/lean/CausalMemory/` contained `RecallSelection.lean`, `ScopedInterpretation.lean`, `ScopedProfile.lean` and `TaskStatus.lean`. Each is byte-identical to the file of the same name in `taskmem/formal/CausalMemory/` (checked with `cmp`), so only one copy is kept. `taskmem/lean/` contributes `ProfileBridge.lean`, the root of the `profile` executable.
- `taskmem/bounded/` contributes the `bounded` executable and the `TaskMemBounded` library. `PaperRefinement.lean` was previously compiled only by `scripts/check-register-wsl`; it is now part of `lake build`.
- `taskmem/manuscript/` contributes the `TaskMemManuscript` library and its examples. Its audit moves to `scripts/AuditManuscript.lean`, the location that `taskmem export-theory` used.
- No module names collide after removing the four duplicates. The libraries own disjoint module prefixes: `CausalMemory`, `TaskMemManuscript`, and the roots `WordPacking`, `Bounded` and `PaperRefinement`.
- `paper/` is copied into `paper/`. Only `README.md` changed: its relative links gained one `../` level and it now points to the enclosing Lake project. The `README.md` entry in `paper/MANIFEST.json` was updated to match. The TeX source, bibliography, figures and PDF are byte-identical.

## New files

| Path | Description |
| --- | --- |
| `lakefile.toml` | The unified Lake configuration: three libraries and three executables, all in `defaultTargets`. |
| `scripts/AuditRefinement.lean` | The `TaskMemBounded` axiom audit, taken from the inline audit in `scripts/check-register-wsl`. |
| `README.md`, `ATTRIBUTION.md`, `.gitignore`, `SHA256SUMS` | Project documentation, this file, the ignore rule for `.lake/`, and the digest list. |

## Copied files

| Path | Origin | Status | Origin SHA-256 |
| --- | --- | --- | --- |
| `CausalMemory/Binary.lean` | `taskmem/formal/CausalMemory/Binary.lean` | identical | `b93af3ea94a7ac920910b9d228e330e427487e256be96acf88d21d97fa8e498d` |
| `CausalMemory/BinaryPacking.lean` | `taskmem/formal/CausalMemory/BinaryPacking.lean` | identical | `01aecedd9b439dabc752ef2145e1f9f0f59b210d1d40ea20ed30f7df8ec9645d` |
| `CausalMemory/Capacity.lean` | `taskmem/formal/CausalMemory/Capacity.lean` | identical | `3d0e46ec9c96f92771c004fefcdf62f785ee3f763fc7fd25edc7e17d527ec1f9` |
| `CausalMemory/ClocklessCapacity.lean` | `taskmem/formal/CausalMemory/ClocklessCapacity.lean` | identical | `168ec47cafb159c4a1fa87f675666ae30bbdafa3074bbd5c5ecc71377d21260b` |
| `CausalMemory/Concentration.lean` | `taskmem/formal/CausalMemory/Concentration.lean` | identical | `214134d395b3da24a5f7dd224a046969e52db4496bdce7daf9df78eece253575` |
| `CausalMemory/Demand.lean` | `taskmem/formal/CausalMemory/Demand.lean` | identical | `b256e0aac7570b57e3810d11275b63450d8b12a13156b82760022e9ef5fa0e14` |
| `CausalMemory/Evidence.lean` | `taskmem/formal/CausalMemory/Evidence.lean` | identical | `6110fdde07dd03fa3f611d39d5866de5e6c31d3ec5da3497bf67453e2337cd3e` |
| `CausalMemory/Hankel.lean` | `taskmem/formal/CausalMemory/Hankel.lean` | identical | `c297bab1230469c41cb7dc2af475ed70f934333e6c058048235efff8bb9b0548` |
| `CausalMemory/IndexedRecall.lean` | `taskmem/formal/CausalMemory/IndexedRecall.lean` | identical | `7854995fac68cf7dc747e2411c4cf1e5d4094f12ee84b3068798fc93651cbd69` |
| `CausalMemory/LogLoss.lean` | `taskmem/formal/CausalMemory/LogLoss.lean` | identical | `38faa568dd58062d63659e8df99c6ab67a118e452983276e9fa1ed3fc64b82b9` |
| `CausalMemory/Migration.lean` | `taskmem/formal/CausalMemory/Migration.lean` | identical | `3f89c1b3e43c1c82bf854952e1232ac286b1f4c6d05553e3b4f4fdca90d47039` |
| `CausalMemory/ObservableWindow.lean` | `taskmem/formal/CausalMemory/ObservableWindow.lean` | identical | `a7e3b1b562acc4d9989afcb6175b76ace44ecfdb08a6ffa95a755d64d677eacb` |
| `CausalMemory/OnlineMigration.lean` | `taskmem/formal/CausalMemory/OnlineMigration.lean` | identical | `e6f5f6b0dcf06917d2b06e47266b7fc94c0c1f2f000fda8b58b6db5a6bb89893` |
| `CausalMemory/Prototypes.lean` | `taskmem/formal/CausalMemory/Prototypes.lean` | identical | `8ca1e408e280f96ed3ce85636b478e517ed44a89110d36f8404404325a851559` |
| `CausalMemory/RecallSelection.lean` | `taskmem/formal/CausalMemory/RecallSelection.lean` | identical | `9b63a897717a00fb0caef1f0e2408ec30f57709d4c1f4586033a80eb13826046` |
| `CausalMemory/Register.lean` | `taskmem/formal/CausalMemory/Register.lean` | identical | `1ff8e612b9452343e646e1a2296ea33bb10473467133b893d12eb3486118e8c2` |
| `CausalMemory/ScopedInterpretation.lean` | `taskmem/formal/CausalMemory/ScopedInterpretation.lean` | identical | `4a04811510f2ed00c64310f35a40ac8d3ef7894638314d6003c0ac355b48feb6` |
| `CausalMemory/ScopedProfile.lean` | `taskmem/formal/CausalMemory/ScopedProfile.lean` | identical | `6dd0f231e7eabae85656bd03193c5560addd71d5f67d6c7d2465bd2db22f5a2d` |
| `CausalMemory/Similarities.lean` | `taskmem/formal/CausalMemory/Similarities.lean` | identical | `a182566116af2b811b5448244e691f36e86100ea1fe9dd3076195aa632ea323c` |
| `CausalMemory/SparseRegister.lean` | `taskmem/formal/CausalMemory/SparseRegister.lean` | identical | `e96c2f32f53b752a7e9edb7c4b12553951a97d44db0d2f4a481096c9f8982ff9` |
| `CausalMemory/StableCover.lean` | `taskmem/formal/CausalMemory/StableCover.lean` | identical | `0a14a4b07dd397067d8743ff5ce76bf13f59695b4168b6e2233e5ac05a35834b` |
| `CausalMemory/StrideCapacity.lean` | `taskmem/formal/CausalMemory/StrideCapacity.lean` | identical | `5d5429dd1038c2662334558007ad9d36e13e69ba5d9968886f5b8e53f71c83ad` |
| `CausalMemory/Sufficiency.lean` | `taskmem/formal/CausalMemory/Sufficiency.lean` | identical | `969c544bcbd69f06fb33cac41754e2fd43aac80a1b8765b9877e47a0157861be` |
| `CausalMemory/TaskStatus.lean` | `taskmem/formal/CausalMemory/TaskStatus.lean` | identical | `507f539bfca71004529d86bd40768c0b251e9ba50651a947dfe4f0e8fc5da27e` |
| `CausalMemory.lean` | `taskmem/formal/CausalMemory.lean` | identical | `86a99abf69ad8bc0c12d86c779bff5f49217f6b9ffdf44c274ce369d4b28c3f7` |
| `ScopedMemoryCLI.lean` | `taskmem/formal/ScopedMemoryCLI.lean` | identical | `91b7cbf9a453d8fe89ea9e7aac6fa25ee4ed450b16ce5521d958b00eb397619e` |
| `lean-toolchain` | `taskmem/formal/lean-toolchain` | identical | `d5edba4e4b8faad9c1baeadb265716d20d03be4d1a2647dc5e35b0c0325bea7b` |
| `lake-manifest.json` | `taskmem/formal/lake-manifest.json` | identical | `70903b588ce2999d0f5a54b10159ed706bc7814a5d9744e74bec8da8da15217f` |
| `scripts/Audit.lean` | `taskmem/formal/scripts/Audit.lean` | identical | `b69356b71e9c0622b4e0f6e11e051176d83bcf53002c70a0e767c724972e2644` |
| `scripts/check-wsl` | `taskmem/formal/scripts/check-wsl` | identical | `e428c5294de3f20e7ef29ce63689c3b1eb8bb660a6b327ac8da2deebb03de50d` |
| `examples/InterpretationCases.lean` | `taskmem/formal/examples/InterpretationCases.lean` | identical | `dbed8e1c6e4a1625f03ca195d00fc0a790ff5181a5d89938351e0b8700e56d15` |
| `examples/ScopedAgentMemory.lean` | `taskmem/formal/examples/ScopedAgentMemory.lean` | identical | `009eca4031d39f4ed485f58a07843a9e94164ca5f17a991ff35caadeba526510` |
| `examples/ArithmeticChecks.lean` | `taskmem/manuscript/examples/ArithmeticChecks.lean` | identical | `c85c2cc7e8cc619d94e361fdc7375585fa346df9be6efaf45f8d2679857f2e6f` |
| `examples/SixStateTables.lean` | `taskmem/manuscript/examples/SixStateTables.lean` | identical | `2044484e5829192956c4a08de8d843e931de6aa1707428d619d1956258f4d81d` |
| `ProfileBridge.lean` | `taskmem/lean/ProfileBridge.lean` | identical | `b6694c3445ad14c0ca271f17ba3307e8b9218f5357b3943332c3e60e1038b583` |
| `WordPacking.lean` | `taskmem/bounded/WordPacking.lean` | identical | `3a54c89785582a58a5ab3a87f97090414b985680d979fe9f8fd765d0c9f549c9` |
| `Bounded.lean` | `taskmem/bounded/Bounded.lean` | identical | `cb65f59c6c7a688b0ab0d57b5593209ecfb3e2f6556e0a18cd3697e047c73a8f` |
| `PaperRefinement.lean` | `taskmem/bounded/PaperRefinement.lean` | identical | `0ebf810b70e1fceef04f2bf69ba142df8fbe320ab1dd4be7609986791a005d2f` |
| `TaskMemManuscript.lean` | `taskmem/manuscript/TaskMemManuscript.lean` | identical | `5e1aa951a39bb98915e07aeaec4407533e66008ee20dc13d81c8b5db443fe64b` |
| `TaskMemManuscript/AdaptiveAddress.lean` | `taskmem/manuscript/TaskMemManuscript/AdaptiveAddress.lean` | identical | `e4336b763324b5fe6be6f374b790807d5878925439b74f56e8dd25ecd79da419` |
| `TaskMemManuscript/AddressCube.lean` | `taskmem/manuscript/TaskMemManuscript/AddressCube.lean` | identical | `a82799237a02d0eb33c0ccbc4cc942067897468a4ae78fd78ecf15a462baab83` |
| `TaskMemManuscript/AggregateCertificates.lean` | `taskmem/manuscript/TaskMemManuscript/AggregateCertificates.lean` | identical | `98a84d71419800de9ff4c87f66e4329c5b82adf7c8fcb849dfcd270eb7af07da` |
| `TaskMemManuscript/AnytimeDemand.lean` | `taskmem/manuscript/TaskMemManuscript/AnytimeDemand.lean` | identical | `5aa37d5b59759ff92d07c58ba45299006367332e9202006c219c380f82ae4e61` |
| `TaskMemManuscript/AnytimeSelection.lean` | `taskmem/manuscript/TaskMemManuscript/AnytimeSelection.lean` | identical | `e918651cd24cee95b891c620371f1e5f0b81f05519c873460cb65cc378a03384` |
| `TaskMemManuscript/BinaryStrideCount.lean` | `taskmem/manuscript/TaskMemManuscript/BinaryStrideCount.lean` | identical | `df8321b59224a87cfe15a90c5726546afb3bba5095aa2062e0f6b22a82815819` |
| `TaskMemManuscript/CenteredMoments.lean` | `taskmem/manuscript/TaskMemManuscript/CenteredMoments.lean` | identical | `503290fac580117deb693dfdb67b2244558079297d7e5ec0003fb786440adf7c` |
| `TaskMemManuscript/ClocklessFibers.lean` | `taskmem/manuscript/TaskMemManuscript/ClocklessFibers.lean` | identical | `4dd99ff3243eef87bf49ba46fef0f7ad21135205bd87b6adee7dc02d4d798c19` |
| `TaskMemManuscript/ConditionalEntropy.lean` | `taskmem/manuscript/TaskMemManuscript/ConditionalEntropy.lean` | identical | `c0bbb34992f8e5939018472768f0d33dc30eab37f53b48a0bb1ca25ce3dadc5e` |
| `TaskMemManuscript/ConditionalHoeffding.lean` | `taskmem/manuscript/TaskMemManuscript/ConditionalHoeffding.lean` | identical | `a70e7d41682e3c417627d37b5d9f17766e723cf7250103f370a4ef11905f3aca` |
| `TaskMemManuscript/DyadicEntropy.lean` | `taskmem/manuscript/TaskMemManuscript/DyadicEntropy.lean` | identical | `aabbfa298fa7fa520884af11540c4c2e0086c266844a16728ac6bbbfe4ac7c6d` |
| `TaskMemManuscript/EditedRevision.lean` | `taskmem/manuscript/TaskMemManuscript/EditedRevision.lean` | identical | `1d146c9ad1025d1232ad2596374a437a409114b7761a5d7cb2ebd3337f5332f9` |
| `TaskMemManuscript/EntropyWindowConverse.lean` | `taskmem/manuscript/TaskMemManuscript/EntropyWindowConverse.lean` | identical | `98d9d3f07b0d2daa473240c012e70237518a5f5223a02ecd085d7d4b13c55024` |
| `TaskMemManuscript/FullPairFibers.lean` | `taskmem/manuscript/TaskMemManuscript/FullPairFibers.lean` | identical | `c6aac1b754d1c2f7887bf7e258027cea7016ac008c1c9cbac918c09792c748ca` |
| `TaskMemManuscript/GridAccuracy.lean` | `taskmem/manuscript/TaskMemManuscript/GridAccuracy.lean` | identical | `8ed216856d1b7fdf5d5d9a1500cfa4a0c5344f4079c99186899643c7ba4170f9` |
| `TaskMemManuscript/HistoryEntropyChain.lean` | `taskmem/manuscript/TaskMemManuscript/HistoryEntropyChain.lean` | identical | `d5f815522c0283cbbe232f4103ad5fc6d09ea837bc5eca0609c73cb0d1cff353` |
| `TaskMemManuscript/LazyMigration.lean` | `taskmem/manuscript/TaskMemManuscript/LazyMigration.lean` | identical | `b1da3ab3560548c6eb20b250068e765707e17067a35f5706dc3ad1f73b704ea5` |
| `TaskMemManuscript/OverlapCapacityUpper.lean` | `taskmem/manuscript/TaskMemManuscript/OverlapCapacityUpper.lean` | identical | `d1e0e610306f8096c72de845928a0cb0b40690570c0c08614d8e1568f2e0ac6f` |
| `TaskMemManuscript/OverlapPacking.lean` | `taskmem/manuscript/TaskMemManuscript/OverlapPacking.lean` | identical | `09ba5aef3d0741179e04fa75b1468a9aa8fc48428ea7f7053f37288b1f531374` |
| `TaskMemManuscript/OverlappingCapacity.lean` | `taskmem/manuscript/TaskMemManuscript/OverlappingCapacity.lean` | identical | `0ec124142666699c93ce5a351c8188cda3d6d3e24b712632569ffad2d5bbe2dd` |
| `TaskMemManuscript/PrefixEntropy.lean` | `taskmem/manuscript/TaskMemManuscript/PrefixEntropy.lean` | identical | `3225e284e98db24110f8891547f972aa3b7a29c99d478d0244f67071813d711b` |
| `TaskMemManuscript/PrefixEntropyEndpoints.lean` | `taskmem/manuscript/TaskMemManuscript/PrefixEntropyEndpoints.lean` | identical | `93d84afca10047c522cf96184ee976375a95696bc60c9cddb5fde608be404c7e` |
| `TaskMemManuscript/PrefixEntropyIncrement.lean` | `taskmem/manuscript/TaskMemManuscript/PrefixEntropyIncrement.lean` | identical | `e1930e393c28b8a2259424adc0a6d4728066084cd5815d8a3c89e9920e6a96f0` |
| `TaskMemManuscript/ProbeOrdering.lean` | `taskmem/manuscript/TaskMemManuscript/ProbeOrdering.lean` | identical | `36ed23db0e398f97437e0b663471ebbef9dc68dac2ced7778f6ae5ae7dc54445` |
| `TaskMemManuscript/RiskNumerics.lean` | `taskmem/manuscript/TaskMemManuscript/RiskNumerics.lean` | identical | `6a443fb247e7a2e158f6d9d3230d197a9bfa1a6afb24afcf4656f9b1878297e3` |
| `TaskMemManuscript/SamplerConditionalVariance.lean` | `taskmem/manuscript/TaskMemManuscript/SamplerConditionalVariance.lean` | identical | `b48c6196e68c3d22d453efd8f8bc886401dc91fff9244ea6293a44a4b567e5cc` |
| `TaskMemManuscript/SignedViews.lean` | `taskmem/manuscript/TaskMemManuscript/SignedViews.lean` | identical | `ffb27e12a3a9871aebe2a8b037c62f50f60bd97e38a44669e0210632e35bc258` |
| `TaskMemManuscript/SimplexMassBound.lean` | `taskmem/manuscript/TaskMemManuscript/SimplexMassBound.lean` | identical | `b3d4401209745bf8f3c4db444ed8e75b91ae15b91513fbf956b9f727d6956ed0` |
| `TaskMemManuscript/SimplexQuantization.lean` | `taskmem/manuscript/TaskMemManuscript/SimplexQuantization.lean` | identical | `4d2f381bda3662f1f55b705aca883c662de6934a36e41c4fd4f3ed7d847dce44` |
| `TaskMemManuscript/SimplexRank.lean` | `taskmem/manuscript/TaskMemManuscript/SimplexRank.lean` | identical | `46a51a4df89da3d9edd907a0082f05e2d01dc94f3aafbe12639d779a048067c3` |
| `TaskMemManuscript/SimplexTotalVariation.lean` | `taskmem/manuscript/TaskMemManuscript/SimplexTotalVariation.lean` | identical | `3dd2ecaa9d8036911b01983fe67468b12b680dfb5b433c314535ede8f4712a8f` |
| `TaskMemManuscript/SingleGeneratorAllWidths.lean` | `taskmem/manuscript/TaskMemManuscript/SingleGeneratorAllWidths.lean` | identical | `329a3a78abc379cdd517acbf0fd3b72c2124345e782e5299d7d7c8406c09403f` |
| `TaskMemManuscript/SixState.lean` | `taskmem/manuscript/TaskMemManuscript/SixState.lean` | identical | `8bbea402c5bbca62aa3823f763437c2f7308d7dd3e41b5261c74e364342058c2` |
| `TaskMemManuscript/SixStateExact.lean` | `taskmem/manuscript/TaskMemManuscript/SixStateExact.lean` | identical | `e92dc70f09d9bee04ab1d03173a1e7bd885bde3b31c689e0fa5dfb29ccf7c79d` |
| `TaskMemManuscript/SixStateMinimum.lean` | `taskmem/manuscript/TaskMemManuscript/SixStateMinimum.lean` | identical | `905b878d81b8f3b175657003e1aeb0ed0814d26db559002b6d5dd6542e9f0d29` |
| `TaskMemManuscript/StationaryInfiniteMMSE.lean` | `taskmem/manuscript/TaskMemManuscript/StationaryInfiniteMMSE.lean` | identical | `7dac059e3451a2bce9cdc6cf4d183a572968d39e145fd3df00db8399289f2f35` |
| `TaskMemManuscript/StationaryLaw.lean` | `taskmem/manuscript/TaskMemManuscript/StationaryLaw.lean` | identical | `a126febe2c4968df7d3e18aca6508ad09b1ab664d7bc2265f5d3c24ae1b4bfb6` |
| `TaskMemManuscript/StationaryProductLaw.lean` | `taskmem/manuscript/TaskMemManuscript/StationaryProductLaw.lean` | identical | `8c76d3ff5a8e9df42fd9b0c7b1def1d7b3a6ec85871f068f6e3e74010b9a246c` |
| `TaskMemManuscript/StationarySampling.lean` | `taskmem/manuscript/TaskMemManuscript/StationarySampling.lean` | identical | `644bcd58e417a159cadc4da9771e8929a0e88b5bbcfd7b0dfa864b8fe4943142` |
| `TaskMemManuscript/StochasticConverseRisk.lean` | `taskmem/manuscript/TaskMemManuscript/StochasticConverseRisk.lean` | identical | `cbb0798390b41c4dc763f394dd248ebbdaa2636a53d7b4517963fde5e6c76ad8` |
| `TaskMemManuscript/StochasticRecall.lean` | `taskmem/manuscript/TaskMemManuscript/StochasticRecall.lean` | identical | `dd4a6cc5df8199bcd370154e8b455fec2022cb4f9457b6a2d711c7c419eb8def` |
| `TaskMemManuscript/StrideFibers.lean` | `taskmem/manuscript/TaskMemManuscript/StrideFibers.lean` | identical | `63c0d8d818a93c6e2fcded5325bb9be103d0377136e854efcc381b9557290652` |
| `TaskMemManuscript/TaylorCertificate.lean` | `taskmem/manuscript/TaskMemManuscript/TaylorCertificate.lean` | identical | `318f99a1eba4d5aa6236b521cf9bb1b474c36c00b2e0f6e7cc157263829a1231` |
| `TaskMemManuscript/TwoGeneratorCapacity.lean` | `taskmem/manuscript/TaskMemManuscript/TwoGeneratorCapacity.lean` | identical | `e417e5ef9ed2acbfbc63ed42d0d77c1fc673dd7890148c9bf9719680ce2a2d62` |
| `scripts/AuditManuscript.lean` | `taskmem/manuscript/AuditManuscript.lean` | identical | `c083eeaedd96d18c7d0f9e39f107ead1b558d308f13ef1f39cf7dd0e759fb695` |
| `paper/causal_memory.tex` | `paper/causal_memory.tex` | identical | `2b7c9c393b9c7852bfa4fe321c1e1ca08d7459c0267c15366516978995be24a4` |
| `paper/references.bib` | `paper/references.bib` | identical | `7a1bc63757e7ce10650bced3bf8453fc3d3e908cf5eae7a77b9f9a6767804021` |
| `paper/plot_memory_families.py` | `paper/plot_memory_families.py` | identical | `93dbfb502fd578ccf67e2175f2143a45c36dcd1a1cf1405d8684150861eaac73` |
| `paper/README.md` | `paper/README.md` | modified | `abf8c1673b1ae9df6dd3b1c1cf9b5a2dcf06f4f80572f781cfe9aaf0b6eae741` |
| `paper/MANIFEST.json` | `paper/MANIFEST.json` | modified | `ccda6e25e588c27a6ce9670f849a535c31d662684a6320fb7722078ed7663d79` |
| `paper/VALIDATION.json` | `paper/VALIDATION.json` | identical | `14d6bd6a33c6e6991d3a6f8a5a15422d09889f8c57523d187df8b8c720ed94bc` |
| `paper/causal_memory.pdf` | `paper/causal_memory.pdf` | identical | `e4eab97a8b287d4781d51461601470761a0c5793fa04cc4f372c1b84df064b47` |
| `paper/.gitignore` | `paper/.gitignore` | identical | `637483b33fa4d8809f81b605829d30f3288552ed0fadfd6b98318711d001324a` |
| `paper/figures/memory_families.json` | `paper/figures/memory_families.json` | identical | `a70ae552c5b0cd310a250b7fd80d818c875da9f07138ca905c6e4bd34bf1a9a6` |
| `paper/figures/memory_families.pdf` | `paper/figures/memory_families.pdf` | identical | `612b755c53eafd8aad92cc9e2c02ec58877981f86960a32d4b062ea67d0440c9` |
| `paper/figures/memory_families.png` | `paper/figures/memory_families.png` | identical | `9acb6dc9c4bbdfa2cd4ea2dc2c628fb48e8a8bc11dfbbc8d64b7f24c5960d519` |
