import Lake
open Lake DSL
package quantumRankProof
require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "0ed37c9258f123a2c76a2175596f75c2bd50f941"
@[default_target]
lean_lib RankClosureProof where
  roots := #[`RankClosureAlmostEvery, `RankClosureArithmetic, `RankClosureBlockIncidence, `RankClosureBounded, `RankClosureCayley, `RankClosureCayleyBound, `RankClosureCayleyChart, `RankClosureCayleyHeight, `RankClosureCayleySynthesis, `RankClosureCertificate, `RankClosureChoiMap, `RankClosureClassification, `RankClosureCoordinate, `RankClosureCounting, `RankClosureCramer, `RankClosureFlagChoi, `RankClosureFlagClassification, `RankClosureFlagCoordinates, `RankClosureFlagIncidence, `RankClosureFlagMixed, `RankClosureFlagPerturbation, `RankClosureFlagRaw, `RankClosureGaussianQ, `RankClosureGrid, `RankClosureGridLines, `RankClosureHeight, `RankClosureHeightRuntime, `RankClosureHermitianGrid, `RankClosureIncidence, `RankClosureInstrument, `RankClosureKraus, `RankClosureMinimalGram, `RankClosurePerturbation, `RankClosurePhysical, `RankClosureRandomCertificate, `RankClosureRandomPolynomial, `RankClosureRandomTest, `RankClosureRandomTrial, `RankClosureRational, `RankClosureRationalHeight, `RankClosureRationalInstrument, `RankClosureRawProbability, `RankClosureRealChart, `RankClosureRealization, `RankClosureSplitExistence, `RankClosureUnivariate]
