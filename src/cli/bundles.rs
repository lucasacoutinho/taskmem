//! Embedded Lean sources from `manuscript/` for offline builders and proof export.
pub(super) type Files = &'static [(&'static str, &'static [u8])];

const PROFILE_LAKEFILE: &[u8] = br#"name = "taskmemProfile"
defaultTargets = ["profile"]

[[lean_lib]]
name = "CausalMemory"
globs = ["CausalMemory.+"]

[[lean_exe]]
name = "profile"
root = "ProfileBridge"
"#;

const BOUNDED_LAKEFILE: &[u8] = br#"name = "taskmemBounded"
defaultTargets = ["bounded"]

[[lean_lib]]
name = "WordPacking"

[[lean_exe]]
name = "bounded"
root = "Bounded"
"#;

macro_rules! manuscript {
    ($name:literal) => {
        ($name, include_bytes!(concat!("../../manuscript/", $name)))
    };
}

pub(super) const PROFILE: Files = &[
    manuscript!("lean-toolchain"),
    ("lakefile.toml", PROFILE_LAKEFILE),
    manuscript!("CausalMemory/ScopedProfile.lean"),
    manuscript!("CausalMemory/ScopedInterpretation.lean"),
    manuscript!("CausalMemory/RecallSelection.lean"),
    manuscript!("CausalMemory/TaskStatus.lean"),
    manuscript!("ProfileBridge.lean"),
];

pub(super) const BOUNDED: Files = &[
    manuscript!("lean-toolchain"),
    ("lakefile.toml", BOUNDED_LAKEFILE),
    manuscript!("Bounded.lean"),
    manuscript!("WordPacking.lean"),
];

pub(super) const PROOF: Files = &[
    manuscript!("CausalMemory/Binary.lean"),
    manuscript!("CausalMemory/BinaryPacking.lean"),
    manuscript!("CausalMemory/Capacity.lean"),
    manuscript!("CausalMemory/ClocklessCapacity.lean"),
    manuscript!("CausalMemory/Concentration.lean"),
    manuscript!("CausalMemory/Demand.lean"),
    manuscript!("CausalMemory/Evidence.lean"),
    manuscript!("CausalMemory/Hankel.lean"),
    manuscript!("CausalMemory/IndexedRecall.lean"),
    manuscript!("CausalMemory/LogLoss.lean"),
    manuscript!("CausalMemory/Migration.lean"),
    manuscript!("CausalMemory/ObservableWindow.lean"),
    manuscript!("CausalMemory/OnlineMigration.lean"),
    manuscript!("CausalMemory/Prototypes.lean"),
    manuscript!("CausalMemory/RecallSelection.lean"),
    manuscript!("CausalMemory/Register.lean"),
    manuscript!("CausalMemory/ScopedInterpretation.lean"),
    manuscript!("CausalMemory/ScopedProfile.lean"),
    manuscript!("CausalMemory/Similarities.lean"),
    manuscript!("CausalMemory/SparseRegister.lean"),
    manuscript!("CausalMemory/StableCover.lean"),
    manuscript!("CausalMemory/StrideCapacity.lean"),
    manuscript!("CausalMemory/Sufficiency.lean"),
    manuscript!("CausalMemory/TaskStatus.lean"),
    manuscript!("CausalMemory.lean"),
    manuscript!("ScopedMemoryCLI.lean"),
    manuscript!("ProfileBridge.lean"),
    manuscript!("WordPacking.lean"),
    manuscript!("Bounded.lean"),
    manuscript!("PaperRefinement.lean"),
    manuscript!("examples/ArithmeticChecks.lean"),
    manuscript!("examples/FoldedTables.lean"),
    manuscript!("examples/InterpretationCases.lean"),
    manuscript!("examples/ScopedAgentMemory.lean"),
    manuscript!("examples/SixStateTables.lean"),
    manuscript!("lake-manifest.json"),
    manuscript!("lakefile.toml"),
    manuscript!("lean-toolchain"),
    manuscript!("scripts/Audit.lean"),
    manuscript!("scripts/AuditManuscript.lean"),
    manuscript!("scripts/AuditRefinement.lean"),
    manuscript!("scripts/check-wsl"),
    manuscript!("scripts/check_pair_covers.py"),
    manuscript!("scripts/check_pair_minimum.py"),
    manuscript!("scripts/check_pair_packing.py"),
    manuscript!("TaskMemManuscript/AdaptiveAddress.lean"),
    manuscript!("TaskMemManuscript/AddressCube.lean"),
    manuscript!("TaskMemManuscript/AggregateCertificates.lean"),
    manuscript!("TaskMemManuscript/AnytimeDemand.lean"),
    manuscript!("TaskMemManuscript/AnytimeSelection.lean"),
    manuscript!("TaskMemManuscript/BinaryStrideCount.lean"),
    manuscript!("TaskMemManuscript/CenteredMoments.lean"),
    manuscript!("TaskMemManuscript/ClocklessFibers.lean"),
    manuscript!("TaskMemManuscript/ConditionalEntropy.lean"),
    manuscript!("TaskMemManuscript/ConditionalHoeffding.lean"),
    manuscript!("TaskMemManuscript/DyadicEntropy.lean"),
    manuscript!("TaskMemManuscript/EditedRevision.lean"),
    manuscript!("TaskMemManuscript/EntropyWindowConverse.lean"),
    manuscript!("TaskMemManuscript/FoldedPacking.lean"),
    manuscript!("TaskMemManuscript/FoldedSampler.lean"),
    manuscript!("TaskMemManuscript/FullPairFibers.lean"),
    manuscript!("TaskMemManuscript/GridAccuracy.lean"),
    manuscript!("TaskMemManuscript/HistoryEntropyChain.lean"),
    manuscript!("TaskMemManuscript/LazyMigration.lean"),
    manuscript!("TaskMemManuscript/OverlapCapacityUpper.lean"),
    manuscript!("TaskMemManuscript/OverlapPacking.lean"),
    manuscript!("TaskMemManuscript/OverlappingCapacity.lean"),
    manuscript!("TaskMemManuscript/PairCapacity.lean"),
    manuscript!("TaskMemManuscript/PairGaps.lean"),
    manuscript!("TaskMemManuscript/PairMixed.lean"),
    manuscript!("TaskMemManuscript/PairPacking.lean"),
    manuscript!("TaskMemManuscript/PairPositive.lean"),
    manuscript!("TaskMemManuscript/PairProjection.lean"),
    manuscript!("TaskMemManuscript/PairShort.lean"),
    manuscript!("TaskMemManuscript/PrefixEntropy.lean"),
    manuscript!("TaskMemManuscript/PrefixEntropyEndpoints.lean"),
    manuscript!("TaskMemManuscript/PrefixEntropyIncrement.lean"),
    manuscript!("TaskMemManuscript/ProbeOrdering.lean"),
    manuscript!("TaskMemManuscript/RiskNumerics.lean"),
    manuscript!("TaskMemManuscript/SamplerConditionalVariance.lean"),
    manuscript!("TaskMemManuscript/SelectionCertificate.lean"),
    manuscript!("TaskMemManuscript/SignedViews.lean"),
    manuscript!("TaskMemManuscript/SimplexMassBound.lean"),
    manuscript!("TaskMemManuscript/SimplexQuantization.lean"),
    manuscript!("TaskMemManuscript/SimplexRank.lean"),
    manuscript!("TaskMemManuscript/SimplexTotalVariation.lean"),
    manuscript!("TaskMemManuscript/SingleGeneratorAllWidths.lean"),
    manuscript!("TaskMemManuscript/SixState.lean"),
    manuscript!("TaskMemManuscript/SixStateExact.lean"),
    manuscript!("TaskMemManuscript/SixStateMinimum.lean"),
    manuscript!("TaskMemManuscript/StationaryInfiniteMMSE.lean"),
    manuscript!("TaskMemManuscript/StationaryLaw.lean"),
    manuscript!("TaskMemManuscript/StationaryProductLaw.lean"),
    manuscript!("TaskMemManuscript/StationarySampling.lean"),
    manuscript!("TaskMemManuscript/StochasticConverseRisk.lean"),
    manuscript!("TaskMemManuscript/StochasticRecall.lean"),
    manuscript!("TaskMemManuscript/StrideFibers.lean"),
    manuscript!("TaskMemManuscript/TaylorCertificate.lean"),
    manuscript!("TaskMemManuscript/TwoGeneratorCapacity.lean"),
    manuscript!("TaskMemManuscript.lean"),
];
