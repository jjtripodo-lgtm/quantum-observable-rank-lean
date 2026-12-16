import Lake
open Lake DSL

package theoremA
require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "0ed37c9258f123a2c76a2175596f75c2bd50f941"

@[default_target]
lean_lib TheoremA where
  roots := #[`MeasurementAssistedUpper, `MeasurementBellTest, `MeasurementBoundaryDual, `MeasurementCHSHLimit, `MeasurementChainAxis, `MeasurementChainExposure, `MeasurementChainIndices, `MeasurementChainIrreducible, `MeasurementChainKind, `MeasurementChainLink, `MeasurementChainMargins, `MeasurementChannelTransport, `MeasurementCodeExtraction, `MeasurementConeSeparation, `MeasurementDensityChannel, `MeasurementDualMatrices, `MeasurementExposedCriterion, `MeasurementExposedRadial, `MeasurementExposedSystem, `MeasurementIgnoreAncilla, `MeasurementJordanBlocks, `MeasurementJordanMatrices, `MeasurementKrausRigidity, `MeasurementLogicalQubit, `MeasurementMatchingMatrices, `MeasurementMatchingPositive, `MeasurementMinimumSettings, `MeasurementMissingChannel, `MeasurementMissingVector, `MeasurementOperationalTheorem, `MeasurementPairLowerComplete, `MeasurementPairLowerReduction, `MeasurementPairNormalization, `MeasurementPauliBank, `MeasurementPhysicalSquares, `MeasurementSchmidtFrame, `MeasurementSectorGeometry, `MeasurementSpectralSign, `MeasurementSupportComplement, `MeasurementThresholdSemantics, `MeasurementTraceDual, `MeasurementTripleSigns, `MeasurementTwoColumnSeparation, `MeasurementUpperComplete, `MeasurementWhitenedBank, `PhysicalStatements, `Solution]
