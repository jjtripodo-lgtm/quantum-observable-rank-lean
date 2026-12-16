# Lean axiom report

Unchanged public source `4f6f8999eb1eb7d06b6fedb491ed10b0d888d6e8`; compiled locally on GNU/Linux.

Lean 4.31.0-rc1 (`fd009949156901e6cf15b6d9bf1122294b8e697a`); Mathlib `0ed37c9258f123a2c76a2175596f75c2bd50f941`.

All 46 published Lean sources passed their SHA-256 manifest and recompiled using the pins above with `lean --trust=0 -DwarningAsError=true` in a Lake dependency environment. The declarations below are those explicitly queried by the source-bundled `#print axioms` commands. This local replay is not independent registry acceptance, human review, or a statement-matching certificate.

| Module | Declaration | Axioms |
|---|---|---|
| `RankClosureAlmostEvery` | `RankClosure.Grid.ae_raw_extreme_instrument_after_common_normalization` | propext; Classical.choice; Quot.sound |
| `RankClosureAlmostEvery` | `RankClosure.Grid.ae_nonzero_real_eval` | propext; Classical.choice; Quot.sound |
| `RankClosureAlmostEvery` | `RankClosure.Grid.ae_full_raw_ranks` | propext; Classical.choice; Quot.sound |
| `RankClosureArithmetic` | `RankClosure.affine_nonneg` | propext; Classical.choice; Quot.sound |
| `RankClosureArithmetic` | `RankClosure.heavy_scalar_endpoint` | propext; Classical.choice; Quot.sound |
| `RankClosureArithmetic` | `RankClosure.small_tag_weighted_endpoint` | propext; Classical.choice; Quot.sound |
| `RankClosureArithmetic` | `RankClosure.endpoint_square_identity` | propext; Classical.choice; Quot.sound |
| `RankClosureArithmetic` | `RankClosure.full_endpoint_nonnegative` | propext; Classical.choice; Quot.sound |
| `RankClosureArithmetic` | `RankClosure.low_rank_cost` | propext; Classical.choice; Quot.sound |
| `RankClosureArithmetic` | `RankClosure.low_cost_square` | propext; Classical.choice; Quot.sound |
| `RankClosureArithmetic` | `RankClosure.high_cost_square` | propext; Classical.choice; Quot.sound |
| `RankClosureArithmetic` | `RankClosure.rank_stratum_budget` | propext; Classical.choice; Quot.sound |
| `RankClosureArithmetic` | `RankClosure.low_rank_stratum` | propext; Classical.choice; Quot.sound |
| `RankClosureArithmetic` | `RankClosure.mixed_weighted_endpoint` | propext; Classical.choice; Quot.sound |
| `RankClosureArithmetic` | `RankClosure.weighted_rank_stratum` | propext; Classical.choice; Quot.sound |
| `RankClosureArithmetic` | `RankClosure.weighted_rank_stratum_nat` | propext; Classical.choice; Quot.sound |
| `RankClosureBlockIncidence` | `RankClosure.piMapRangeEquiv` | propext; Classical.choice; Quot.sound |
| `RankClosureBlockIncidence` | `RankClosure.finrank_piMap_range` | propext; Classical.choice; Quot.sound |
| `RankClosureBlockIncidence` | `RankClosure.twice_rank_le_of_sum_zero` | propext; Classical.choice; Quot.sound |
| `RankClosureBlockIncidence` | `RankClosure.sum_sandwich_eq` | propext; Classical.choice; Quot.sound |
| `RankClosureBlockIncidence` | `RankClosure.relation_forces_half` | propext; Classical.choice; Quot.sound |
| `RankClosureBlockIncidence` | `RankClosure.GoodBlockFrame` | propext; Classical.choice; Quot.sound |
| `RankClosureBlockIncidence` | `RankClosure.card_good_frames_fixed_nonzero` | propext; Classical.choice; Quot.sound |
| `RankClosureBlockIncidence` | `RankClosure.card_block_rank_profile_le` | propext; Classical.choice; Quot.sound |
| `RankClosureBlockIncidence` | `RankClosure.card_summed_strata` | propext; Classical.choice; Quot.sound |
| `RankClosureBlockIncidence` | `RankClosure.card_good_frames_with_relation` | propext; Classical.choice; Quot.sound |
| `RankClosureBounded` | `RankClosure.Grid.sharp_grid_from_real_frame` | propext; Classical.choice; Quot.sound |
| `RankClosureBounded` | `RankClosure.Grid.bounded_gaussian_integer_raw_instrument` | propext; Classical.choice; Quot.sound |
| `RankClosureCayley` | `RankClosure.Grid.cayleyStack_isometry` | propext; Classical.choice; Quot.sound |
| `RankClosureCayley` | `RankClosure.Grid.exists_skew_extension` | propext; Classical.choice; Quot.sound |
| `RankClosureCayleyBound` | `RankClosure.Grid.cayley_grid_from_isometry` | propext; Classical.choice; Quot.sound |
| `RankClosureCayleyChart` | `RankClosure.Grid.isometry_cayley_up_to_phase` | propext; Classical.choice; Quot.sound |
| `RankClosureCayleyHeight` | `RankClosure.Grid.cayley_num_den_height` | propext; Classical.choice; Quot.sound |
| `RankClosureCayleyHeight` | `RankClosure.Grid.rationalize_gaussian_ratio` | propext; Classical.choice; Quot.sound |
| `RankClosureCayleySynthesis` | `RankClosure.Grid.polyStackSynth_eval` | propext; Classical.choice; Quot.sound |
| `RankClosureCayleySynthesis` | `RankClosure.Grid.polyStackSynth_degree` | propext; Classical.choice; Quot.sound |
| `RankClosureCertificate` | `RankClosure.Grid.extreme_instrument_common_bounded_kraus` | propext; Classical.choice; Quot.sound |
| `RankClosureChoiMap` | `RankClosure.choiEquiv` | propext; Classical.choice; Quot.sound |
| `RankClosureChoiMap` | `RankClosure.choi_pos_of_completelyPositive` | propext; Classical.choice; Quot.sound |
| `RankClosureClassification` | `RankClosure.disjoint_frame_ranges_of_product_injective` | propext; Classical.choice; Quot.sound |
| `RankClosureClassification` | `RankClosure.extreme_povm_rank_constraints` | propext; Classical.choice; Quot.sound |
| `RankClosureClassification` | `RankClosure.extreme_povm_rank_profile_iff` | propext; Classical.choice; Quot.sound |
| `RankClosureCoordinate` | `RankClosure.synthMat` | none |
| `RankClosureCoordinate` | `RankClosure.synthMat_map` | propext; Quot.sound |
| `RankClosureCoordinate` | `RankClosure.synthMat_mulVec_apply` | propext; Classical.choice; Quot.sound |
| `RankClosureCoordinate` | `RankClosure.synthMat_injective_iff` | propext; Classical.choice; Quot.sound |
| `RankClosureCoordinate` | `RankClosure.exists_split_synthesis_left_inverse` | propext; Classical.choice; Quot.sound |
| `RankClosureCoordinate` | `RankClosure.exists_integral_synthesis_test` | propext; Classical.choice; Quot.sound |
| `RankClosureCounting` | `RankClosure.zeroCompEquiv` | propext; Classical.choice; Quot.sound |
| `RankClosureCounting` | `RankClosure.card_zero_comp` | propext; Classical.choice; Quot.sound |
| `RankClosureCounting` | `RankClosure.card_matrix_annihilators` | propext; Classical.choice; Quot.sound |
| `RankClosureCounting` | `RankClosure.rank_factor_orbit_count` | propext; Classical.choice; Quot.sound |
| `RankClosureCounting` | `RankClosure.half_full_gauge_group` | propext; Classical.choice; Quot.sound |
| `RankClosureCounting` | `RankClosure.card_rank_matrices_le` | propext; Classical.choice; Quot.sound |
| `RankClosureCounting` | `RankClosure.card_zero_product_stratum` | propext; Classical.choice; Quot.sound |
| `RankClosureCounting` | `RankClosure.card_zero_product_stratum_le` | propext; Classical.choice; Quot.sound |
| `RankClosureCramer` | `RankClosure.Grid.cayleyNum_eq` | propext; Classical.choice; Quot.sound |
| `RankClosureCramer` | `RankClosure.Grid.cayleyNumLine_degree` | propext; Classical.choice; Quot.sound |
| `RankClosureFlagChoi` | `RankClosure.traceOutput_tag_sandwich` | propext; Classical.choice; Quot.sound |
| `RankClosureFlagChoi` | `RankClosure.tag_congruence_injective_of_flag` | propext; Classical.choice; Quot.sound |
| `RankClosureFlagChoi` | `RankClosure.extreme_choi_of_normalized_frame` | propext; Classical.choice; Quot.sound |
| `RankClosureFlagChoi` | `RankClosure.raw_flag_frame_realizes_extreme_choi` | propext; Classical.choice; Quot.sound |
| `RankClosureFlagChoi` | `RankClosure.admissible_profile_realizes_extreme_choi` | propext; Classical.choice; Quot.sound |
| `RankClosureFlagClassification` | `RankClosure.extreme_choi_rank_constraints` | propext; Classical.choice; Quot.sound |
| `RankClosureFlagClassification` | `RankClosure.extreme_choi_rank_profile_iff` | propext; Classical.choice; Quot.sound |
| `RankClosureFlagCoordinates` | `RankClosure.flagSynthMat_injective_iff` | propext; Classical.choice; Quot.sound |
| `RankClosureFlagCoordinates` | `RankClosure.exists_split_flag_synthesis_left_inverse` | propext; Classical.choice; Quot.sound |
| `RankClosureFlagCoordinates` | `RankClosure.exists_flag_integral_synthesis_test` | propext; Classical.choice; Quot.sound |
| `RankClosureFlagIncidence` | `RankClosure.sum_flag_slots` | propext; Classical.choice; Quot.sound |
| `RankClosureFlagIncidence` | `RankClosure.card_flag_good_frames_fixed_nonzero` | propext; Classical.choice; Quot.sound |
| `RankClosureFlagIncidence` | `RankClosure.card_flag_good_frames_with_relation` | propext; Classical.choice; Quot.sound |
| `RankClosureFlagIncidence` | `RankClosure.exists_flag_split_frames` | propext; Classical.choice; Quot.sound |
| `RankClosureFlagMixed` | `RankClosure.sandwich_single_flag` | propext; Classical.choice; Quot.sound |
| `RankClosureFlagMixed` | `RankClosure.flag_mixed_bound_of_product_injective` | propext; Classical.choice; Quot.sound |
| `RankClosureFlagPerturbation` | `RankClosure.flag_hermitian_relation_vanishes` | propext; Classical.choice; Quot.sound |
| `RankClosureFlagPerturbation` | `RankClosure.flag_product_injective_of_extreme` | propext; Classical.choice; Quot.sound |
| `RankClosureFlagRaw` | `RankClosure.exists_flag_physical_raw_frame` | propext; Classical.choice; Quot.sound |
| `RankClosureGaussianQ` | `RankClosure.Grid.cayleyStack_mem_subfield` | propext; Classical.choice; Quot.sound |
| `RankClosureGaussianQ` | `RankClosure.Grid.skewReal_gaussianQ` | propext; Classical.choice; Quot.sound |
| `RankClosureGrid` | `RankClosure.Grid.degree_det_left_test` | propext; Classical.choice; Quot.sound |
| `RankClosureGrid` | `RankClosure.Grid.grid_all_coordinates` | propext; Classical.choice; Quot.sound |
| `RankClosureGridLines` | `RankClosure.Grid.synthesis_column_degree` | propext; Classical.choice; Quot.sound |
| `RankClosureGridLines` | `RankClosure.Grid.sum_rowCost` | propext; Classical.choice; Quot.sound |
| `RankClosureHeight` | `RankClosure.Grid.det_norm_le_factorial` | propext; Classical.choice; Quot.sound |
| `RankClosureHeight` | `RankClosure.Grid.skewReal_integer_norm` | propext; Classical.choice; Quot.sound |
| `RankClosureHeightRuntime` | `RankClosure.Grid.finite_cayley_rational_height` | propext; Classical.choice; Quot.sound |
| `RankClosureHermitianGrid` | `RankClosure.Grid.skewReal_surjective` | propext; Classical.choice; Quot.sound |
| `RankClosureHermitianGrid` | `RankClosure.Grid.skewLine_degree` | propext; Classical.choice; Quot.sound |
| `RankClosureIncidence` | `RankClosure.preimageKerEquiv` | propext; Classical.choice; Quot.sound |
| `RankClosureIncidence` | `RankClosure.card_preimage_uniform` | propext; Classical.choice; Quot.sound |
| `RankClosureIncidence` | `RankClosure.factorRestriction` | propext; Classical.choice; Quot.sound |
| `RankClosureIncidence` | `RankClosure.factorRestriction_surj` | propext; Classical.choice; Quot.sound |
| `RankClosureIncidence` | `RankClosure.card_rank_maps_le` | propext; Classical.choice; Quot.sound |
| `RankClosureIncidence` | `RankClosure.card_zero_comp_stratum` | propext; Classical.choice; Quot.sound |
| `RankClosureIncidence` | `RankClosure.card_zero_comp_stratum_le` | propext; Classical.choice; Quot.sound |
| `RankClosureIncidence` | `RankClosure.card_fixed_relation_stratum_le` | propext; Classical.choice; Quot.sound |
| `RankClosureIncidence` | `RankClosure.card_fixed_relation_budget` | propext; Classical.choice; Quot.sound |
| `RankClosureIncidence` | `RankClosure.card_profile_relation` | propext; Classical.choice; Quot.sound |
| `RankClosureInstrument` | `RankClosure.sum_traceOutput_iff_trace_preserving` | propext; Classical.choice; Quot.sound |
| `RankClosureInstrument` | `RankClosure.image_extreme_instruments` | propext; Classical.choice; Quot.sound |
| `RankClosureInstrument` | `RankClosure.extreme_instrument_minimal_kraus_rank_profile_iff` | propext; Classical.choice; Quot.sound |
| `RankClosureKraus` | `RankClosure.isLeast_kraus_size` | propext; Classical.choice; Quot.sound |
| `RankClosureKraus` | `RankClosure.completelyPositive_iff_choi_pos` | propext; Classical.choice; Quot.sound |
| `RankClosureKraus` | `RankClosure.exists_minimal_kraus_of_choi_pos` | propext; Classical.choice; Quot.sound |
| `RankClosureMinimalGram` | `RankClosure.exists_minimal_gram` | propext; Classical.choice; Quot.sound |
| `RankClosurePerturbation` | `RankClosure.scalar_bounds_for_hermitian` | propext; Classical.choice; Quot.sound |
| `RankClosurePerturbation` | `RankClosure.simultaneous_hermitian_step` | propext; Classical.choice; Quot.sound |
| `RankClosurePerturbation` | `RankClosure.hermitian_relation_vanishes_of_extreme` | propext; Classical.choice; Quot.sound |
| `RankClosurePerturbation` | `RankClosure.product_injective_of_extremal` | propext; Classical.choice; Quot.sound |
| `RankClosurePhysical` | `RankClosure.decomposition_annihilates_frame_kernel` | propext; Classical.choice; Quot.sound |
| `RankClosurePhysical` | `RankClosure.supported_factorization` | propext; Classical.choice; Quot.sound |
| `RankClosurePhysical` | `RankClosure.extremal_of_product_injective` | propext; Classical.choice; Quot.sound |
| `RankClosurePhysical` | `RankClosure.injective_tag_congruence` | propext; Classical.choice; Quot.sound |
| `RankClosurePhysical` | `RankClosure.right_inverse_of_congruence_injective` | propext; Classical.choice; Quot.sound |
| `RankClosurePhysical` | `RankClosure.actual_rank_of_frame_right_inverse` | propext; Classical.choice; Quot.sound |
| `RankClosurePhysical` | `RankClosure.normalized_extreme_and_ranks` | propext; Classical.choice; Quot.sound |
| `RankClosurePhysical` | `RankClosure.stack_gram` | propext; Classical.choice; Quot.sound |
| `RankClosurePhysical` | `RankClosure.exists_whitener` | propext; Classical.choice; Quot.sound |
| `RankClosurePhysical` | `RankClosure.raw_frame_realizes_extreme` | propext; Classical.choice; Quot.sound |
| `RankClosurePhysical` | `RankClosure.coordinate_stack_injective` | propext; Classical.choice; Quot.sound |
| `RankClosurePhysical` | `RankClosure.coordinate_products_injective` | propext; Classical.choice; Quot.sound |
| `RankClosurePhysical` | `RankClosure.all_profiles_of_rank_sum_eq_dim` | propext; Classical.choice; Quot.sound |
| `RankClosureRandomCertificate` | `RankClosure.Grid.admissible_instrument_random_failure_lt_half` | propext; Classical.choice; Quot.sound |
| `RankClosureRandomPolynomial` | `RankClosure.Grid.cayleyMv_degree` | propext; Classical.choice; Quot.sound |
| `RankClosureRandomPolynomial` | `RankClosure.Grid.mvStackSynth_eval` | propext; Classical.choice; Quot.sound |
| `RankClosureRandomPolynomial` | `RankClosure.Grid.mvStackSynth_degree` | propext; Classical.choice; Quot.sound |
| `RankClosureRandomTest` | `RankClosure.Grid.cayley_rank_polynomial` | propext; Classical.choice; Quot.sound |
| `RankClosureRandomTrial` | `RankClosure.Grid.failing_grid_fraction` | propext; Classical.choice; Quot.sound |
| `RankClosureRational` | `RankClosure.Grid.normalized_stack_from_raw` | propext; Classical.choice; Quot.sound |
| `RankClosureRational` | `RankClosure.Grid.bounded_cayley_rational_normalized_instrument` | propext; Classical.choice; Quot.sound |
| `RankClosureRationalHeight` | `RankClosure.Grid.bounded_height_normalized_instrument` | propext; Classical.choice; Quot.sound |
| `RankClosureRationalInstrument` | `RankClosure.Grid.exists_extreme_instrument_with_rational_kraus` | propext; Classical.choice; Quot.sound |
| `RankClosureRawProbability` | `RankClosure.Grid.raw_instrument_failure_lt_half` | propext; Classical.choice; Quot.sound |
| `RankClosureRawProbability` | `RankClosure.Grid.raw_grid_failure_fraction` | propext; Classical.choice; Quot.sound |
| `RankClosureRealChart` | `RankClosure.Grid.admissible_real_chart_failure` | propext; Classical.choice; Quot.sound |
| `RankClosureRealization` | `RankClosure.rowStack` | none |
| `RankClosureRealization` | `RankClosure.exists_physical_raw_frame` | propext; Classical.choice; Quot.sound |
| `RankClosureRealization` | `RankClosure.admissible_profile_realizes_extreme_povm` | propext; Classical.choice; Quot.sound |
| `RankClosureSplitExistence` | `RankClosure.coordAut` | propext; Classical.choice; Quot.sound |
| `RankClosureSplitExistence` | `RankClosure.coordAut_injective` | propext; Classical.choice; Quot.sound |
| `RankClosureSplitExistence` | `RankClosure.half_inputs_from_aut` | propext; Classical.choice; Quot.sound |
| `RankClosureSplitExistence` | `RankClosure.half_rectangular_maps` | propext; Classical.choice; Quot.sound |
| `RankClosureSplitExistence` | `RankClosure.unpackFrames` | propext; Classical.choice; Quot.sound |
| `RankClosureSplitExistence` | `RankClosure.card_good_frames_lower` | propext; Classical.choice; Quot.sound |
| `RankClosureSplitExistence` | `RankClosure.exists_split_frames` | propext; Classical.choice; Quot.sound |
| `RankClosureUnivariate` | `RankClosure.Univariate.common_real_nonroot` | propext; Classical.choice; Quot.sound |
| `RankClosureUnivariate` | `RankClosure.Univariate.common_real_nonsingular` | propext; Classical.choice; Quot.sound |
| `RankClosureUnivariate` | `RankClosure.Univariate.common_real_injective_of_left_test` | propext; Classical.choice; Quot.sound |
| `RankClosureUnivariate` | `RankClosure.Univariate.quadraticPath_real_conjugacy` | propext; Classical.choice; Quot.sound |
| `RankClosureUnivariate` | `RankClosure.Univariate.quadraticPath_at_zero` | propext; Classical.choice; Quot.sound |
| `RankClosureUnivariate` | `RankClosure.Univariate.quadraticPath_at_negI_left` | propext; Classical.choice; Quot.sound |
| `RankClosureUnivariate` | `RankClosure.Univariate.quadraticPath_at_negI_right` | propext; Classical.choice; Quot.sound |

46 files, 152 declaration reports. Distinct axioms: Classical.choice, Quot.sound, propext.
Axiom profile counts: {('propext', 'Classical.choice', 'Quot.sound'): 149, (): 2, ('propext', 'Quot.sound'): 1}.
