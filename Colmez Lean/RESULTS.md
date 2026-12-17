# Manuscript proof map

The source draft is identified in [the project README](../README.md). Line numbers refer to that copy. The underlying [guide](audit/Guide.json) and [historical proof records](audit/publication.json) preserve the correspondence used for verification. Several entries refer to a group of lemmas needed for a single argument.

The period and height statements take the cited Galois CM average as an explicit hypothesis. The marked lower bound is independent of it. The direct-image formula used for the two-sided vacuum estimate is also explicit.

## `thm:period` at line 75

The unique rational height on CM⁰ and its value on every balanced complex class function after extension of scalars. The Galois CM average is explicit.

- [`Colmez.colmez_conjecture`](ColmezArithmetic/RationalTheorem.lean)
- [`Colmez.colmez_period_theorem`](ColmezArithmetic/ColmezFunctional.lean)
- [`Colmez.IsColmezHeight.formula`](ColmezArithmetic/RationalTheorem.lean)
- [`Colmez.colmez_on_CMZero`](ColmezArithmetic/RationalValue.lean)
- [`Colmez.cmZero_topological`](ColmezArithmetic/CMTopology.lean)
- [`Colmez.cmZero_span`](ColmezArithmetic/RationalCM.lean)
- [`Colmez.rational_presentation`](ColmezArithmetic/RationalPresentation.lean)

## `cor:height` at line 94

Type totals, abelian schemes and varieties over number fields, including CM actions defined after finite extension. The analytic formula uses one average on a normal CM splitting field.

- [`Colmez.PotentialSignature.colmez`](ColmezArithmetic/StableExtension.lean)
- [`Colmez.IsColmezHeight.faltings`](ColmezArithmetic/RationalTypes.lean)
- [`Colmez.IsColmezHeight.height`](ColmezArithmetic/RationalTheorem.lean)
- [`Colmez.HasSignature.colmez`](ColmezArithmetic/YuanZhang.lean)
- [`Colmez.HasVarietySignature.colmez`](ColmezArithmetic/StableVariety.lean)
- [`Colmez.PotentialSignature.stable_iff`](ColmezArithmetic/StableExtension.lean)
- [`Colmez.PotentialSignature.faltings`](ColmezArithmetic/StableRational.lean)
- [`Colmez.PotentialSignature.varietyHeight_lower_bound`](ColmezArithmetic/StableRational.lean)

## `thm:sign` at line 134

The intrinsic height and the Arakelov degree on the integral tensor of both quotient lines, computed with any nonzero section. The lower bound uses no average.

- [`Colmez.marked_height_lower_bound`](ColmezArithmetic/IntrinsicSign.lean)
- [`Colmez.quotient_lower_bound`](ColmezArithmetic/QuotientDegree.lean)
- [`Colmez.quotientDegree_eq`](ColmezArithmetic/QuotientDegree.lean)
- [`Colmez.Measured.evaluation_kernel`](ColmezArithmetic/MeasuredQuotient.lean)
- [`Colmez.CMModel.tensor_lower_bound`](ColmezArithmetic/CotangentTensor.lean)
- [`Colmez.CMModel.tensor_degree_eq`](ColmezArithmetic/CotangentTensor.lean)
- [`Colmez.log_section_index`](ColmezArithmetic/IntegralDegree.lean)
- [`SharedLean.TensorLine.sectionQuotient`](../Shared%20Lean/SharedLean/TensorLine.lean)

## `lem:ramification` at line 306

Uniformizer differences, inertia fibres and the lower ramification filtration.

- [`Colmez.ramification_uniformizers`](ColmezArithmetic/Ramification.lean)
- [`Colmez.inertia_fiber_order`](ColmezArithmetic/LabelDegree.lean)
- [`SharedLean.CM.sum_breaks`](../Shared%20Lean/SharedLean/CM/Ramification.lean)

## `prop:comparison` at line 331

Comparison with measured periods, both orders of the defining identity and the two finite valuation gaps.

- [`Colmez.component_comparison`](ColmezArithmetic/IntrinsicComparison.lean)
- [`Colmez.IsColmezHeight.pair`](ColmezArithmetic/RationalPairs.lean)
- [`Colmez.CMModel.quotient_gaps`](ColmezArithmetic/MeasuredQuotientLines.lean)
- [`Colmez.IsColmezHeight.tensor_comparison`](ColmezArithmetic/TensorComparison.lean)
- [`Colmez.CMModel.tensorMetric_betti`](ColmezArithmetic/CotangentTensor.lean)
- [`Colmez.CMModel.tensor_equality`](ColmezArithmetic/TensorComparison.lean)

## `lem:length` at line 448

The averaged tangent norm in the primitive Lie frame with its degree correction.

- [`Colmez.tangent_length`](ColmezArithmetic/Tangent.lean)

## `cor:induced` at line 495

Induction at a specified lift, expressed with root discriminants or the relative different.

- [`Colmez.induced_component_height`](ColmezArithmetic/IntrinsicInduction.lean)
- [`Colmez.induced_component_different`](ColmezArithmetic/IntrinsicInduction.lean)

## `prop:onesign` at line 513

Both directions of both approximate criteria. The overfield may vary with the tolerance.

- [`Colmez.GeometricPeriod.approx_criteria`](ColmezArithmetic/IntrinsicCriterion.lean)
- [`Colmez.period_iff_approx`](Colmez/Overfield.lean)

## `lem:separation` at line 603

The overfield and its local conditions, including the choice of a lift of the mark.

- [`Colmez.exists_bottom_data`](ColmezArithmetic/SeparationBottom.lean)
- [`Colmez.exists_refined_bottom`](ColmezArithmetic/SeparationChebotarev.lean)
- [`Colmez.exists_chosen_bottom`](ColmezArithmetic/ChosenBottom.lean)

## `lem:theta-line` at line 639

The theta line and the compatible polarized family used at the stages, via signed Weil data.

- [`Colmez.ChosenBottom.Stage.thetaLine`](ColmezArithmetic/SeparationWeilPolarized.lean)
- [`Colmez.ChosenBottom.Stage.FinitePolarization.exists_principal`](ColmezArithmetic/SeparationWeilBaseStage.lean)
- [`Colmez.ChosenBottom.Stage.family_compatible`](ColmezArithmetic/SeparationWeilFamilyCoherence.lean)

## `lem:split` at line 678

Construction of the splitting character with its finite and infinite restrictions.

- [`Colmez.RefinedBottom.splitting_character`](ColmezArithmetic/SeparationSplitting.lean)

## `lem:levels` at line 779

Quantitative prime windows, level selection and Gaussian generators.

- [`Colmez.Scales.splitWindow`](ColmezArithmetic/SeparationLevels.lean)
- [`Colmez.Scales.levels_of_splitWindow`](ColmezArithmetic/SeparationSelection.lean)
- [`Colmez.Scales.SplitLevels.gaussian_generators`](ColmezArithmetic/SeparationSelection.lean)

## `prop:rank` at line 941

A kernel loss bound followed by explicit independent short images on the trace kernel.

- [`Colmez.ChosenBottom.Stage.comparison_of_period`](ColmezArithmetic/StageMoment.lean)
- [`Colmez.ChosenBottom.Stage.rank_short`](ColmezArithmetic/StageSelection.lean)
- [`Colmez.ChosenBottom.Stage.raw_selection`](ColmezArithmetic/StageSelection.lean)

## `lem:pullback` at line 1141

Source level and index, class count and freeness for the levels used in the lifts.

- [`Colmez.ChosenBottom.Stage.fillingData_source`](ColmezArithmetic/RankFillingClasses.lean)
- [`Colmez.ChosenBottom.Stage.fillingData_index`](ColmezArithmetic/RankFillingClasses.lean)
- [`Colmez.RankFilling.class_count`](ColmezArithmetic/RankFillingClasses.lean)
- [`Colmez.ChosenBottom.Stage.integrated_free`](ColmezArithmetic/SeparationLiftLevels.lean)

## `lem:ratio` at line 1307

The ratio in the mixed second moment and its two power bounds.

- [`Colmez.ChosenBottom.Stage.fillingData_ratio`](ColmezArithmetic/RankMomentFormula.lean)
- [`Colmez.RankFilling.ratio_formula`](ColmezArithmetic/RankMomentFormula.lean)
- [`Colmez.RankFilling.ratio_window`](ColmezArithmetic/RankMomentCompare.lean)

## `lem:poincare` at line 1418

The normalized column estimates feed a mixed Gram bound for the actual kernel map.

- [`Colmez.RankFilling.normalized_columns`](ColmezArithmetic/RankPoincarePeriod.lean)
- [`Colmez.ChosenBottom.Stage.poincare_fit`](ColmezArithmetic/RankPoincareFit.lean)
- [`Colmez.ChosenBottom.Stage.filling_gram`](ColmezArithmetic/RankStageFilling.lean)

## `prop:bessel` at line 1496

Selection by the translated second moment, represented by a Riesz map and its rank loss.

- [`Colmez.ChosenBottom.Stage.unfolded_moment`](ColmezArithmetic/RankPeriodComparison.lean)
- [`Colmez.ChosenBottom.Stage.period_of_sums`](ColmezArithmetic/RankPeriodComparison.lean)
- [`Colmez.ChosenBottom.Stage.rieszPeriod`](ColmezArithmetic/RankPeriodComparison.lean)

## `lem:descent` at line 1702

The split indicator and the adjoint construction of an injective descent.

- [`Colmez.RankChain.first_lift_injective`](ColmezArithmetic/RankRallis.lean)
- [`Colmez.RankChain.exists_injective_descent`](ColmezArithmetic/RankOpposite.lean)

## `lem:exchange` at line 1773

Exchange in the arithmetic and triangular realizations, with the scalar retained.

- [`Colmez.RankChain.arithmetic_exchange`](ColmezArithmetic/RankExchange.lean)
- [`Colmez.RankChain.Triangle.exchange`](ColmezArithmetic/RankTriangleChain.lean)

## `prop:chain` at line 1849

Injectivity for partial rows and the lower theta chain.

- [`Colmez.RankChain.Triangle.injective`](ColmezArithmetic/RankTriangleChain.lean)
- [`Colmez.RankChain.Triangle.lower_injective`](ColmezArithmetic/RankTriangleChain.lean)
- [`Colmez.ChosenBottom.Stage.lower_chain`](ColmezArithmetic/StageLower.lean)

## `lem:source` at line 1888

Dimensions of the translated fixed spaces, trace kernel and short spanning vectors.

- [`Colmez.ChosenBottom.Stage.translation_fixed_eq`](ColmezArithmetic/RankResidues.lean)
- [`Colmez.ChosenBottom.Stage.source_rank`](ColmezArithmetic/StageShort.lean)
- [`Colmez.ChosenBottom.Stage.short_span`](ColmezArithmetic/StageShort.lean)
- [`Colmez.Short.span_isShort_eq_top`](ColmezArithmetic/ShortBasis.lean)

## `prop:comparison-chain` at line 2019

The common scalar and the upper map on the trace kernel are assembled from translated tensors.

- [`Colmez.ChosenBottom.Stage.GradedRow.comparison_integral`](ColmezArithmetic/RankRowIntegral.lean)
- [`Colmez.ChosenBottom.Stage.translatedTensor_gluing`](ColmezArithmetic/RankGluedTensor.lean)
- [`Colmez.ChosenBottom.Stage.translated_sum`](ColmezArithmetic/StageThetaChain.lean)

## `lem:pair` at line 2275

Interior even rows and the last coefficient in the compact realization.

- [`Colmez.ChosenBottom.Stage.GradedRow.even_of_middle`](ColmezArithmetic/RankPairRow.lean)
- [`Colmez.ChosenBottom.Stage.GradedRow.last_coefficient`](ColmezArithmetic/RankLastCoefficient.lean)
- [`Colmez.Seesaw.even_on_of_pairs`](ColmezArithmetic/SeesawRestricted.lean)

## `lem:support` at line 2348

Split invariance and vanishing of the relevant integrand under the trace restriction.

- [`Colmez.ChosenBottom.Stage.GradedRow.split_of_invariant`](ColmezArithmetic/RankRowSplit.lean)
- [`Colmez.Seesaw.invariant_of_even`](ColmezArithmetic/SeesawPairSupport.lean)
- [`Colmez.Seesaw.vanish_of_levi`](ColmezArithmetic/SeesawSupport.lean)

## `lem:coset` at line 2448

Compact cutting, the adelic coset sum and the scalar independent of the source column.

- [`Colmez.Seesaw.adelic_coset_sum`](ColmezArithmetic/SeesawCosets.lean)
- [`Colmez.Seesaw.form_cut_comparison`](ColmezArithmetic/SeesawDescent.lean)
- [`Colmez.ChosenBottom.Stage.GradedRow.comparison_sum`](ColmezArithmetic/RankRowCut.lean)

## `lem:invariant` at line 2509

The invariant integral is identified with the restricted evaluation via row comparisons.

- [`Colmez.ChosenBottom.Stage.GradedRow.integral_restriction`](ColmezArithmetic/RankRowIntegral.lean)
- [`Colmez.ChosenBottom.Stage.GradedRow.comparison_integral`](ColmezArithmetic/RankRowIntegral.lean)
- [`Colmez.Seesaw.form_cut_identity`](ColmezArithmetic/SeesawDescent.lean)

## `lem:integral-tensor` at line 2552

Integral Fourier coefficients, their mass bound and the sum of translated pure tensors.

- [`Colmez.Seesaw.cleared_integral`](Colmez/SeesawCoefficients.lean)
- [`Colmez.Seesaw.cleared_mass`](Colmez/SeesawCoefficients.lean)
- [`Colmez.ChosenBottom.Stage.translatedTensor_gluing`](ColmezArithmetic/RankGluedTensor.lean)

## `prop:arch` at line 2724

The stage proof bounds the stacked columns used in the determinant. It averages the weighted row costs, keeps the terminal restriction term and proves the normalized archimedean loss tends to zero.

- [`Colmez.Arch.schur_edge_bound`](ColmezArithmetic/ArchJet.lean)
- [`Colmez.ChosenBottom.Stage.edge_cost`](ColmezArithmetic/StageArch.lean)
- [`Colmez.ChosenBottom.Stage.stack_expansion`](ColmezArithmetic/StageSums.lean)
- [`Colmez.ChosenBottom.Stage.mean_bound_of_transfer`](ColmezArithmetic/StageMeans.lean)
- [`Colmez.Arch.mean_columnCost`](Colmez/ArchChain.lean)
- [`Colmez.Arch.complex_bound`](Colmez/ArchChain.lean)
- [`Colmez.Arch.System.evaluatedWindow`](Colmez/ArchWindow.lean)
- [`Colmez.Scales.Windows.arch_loss`](Colmez/ScalesSequence.lean)

## `lem:transport` at line 2776

The main path transports the full Taylor series semilinearly from algebraic division data and handles the phase uniformly in the jet order. Algebraicity of individual moved jets is a separate corollary.

- [`Colmez.ChosenBottom.Stage.primitive_of_algebraic`](ColmezArithmetic/SeparationVacuumArithmeticStage.lean)
- [`Colmez.ChosenBottom.Stage.primitive_of_division`](ColmezArithmetic/SeparationVacuumComparison.lean)
- [`Colmez.Vacuum.of_primitive_translates`](ColmezArithmetic/SeparationVacuumJets.lean)
- [`Colmez.Vacuum.Tate.transport`](ColmezArithmetic/SeparationVacuumConjugate.lean)
- [`Colmez.Arch.conjugation_of_translates`](ColmezArithmetic/ArchTransport.lean)

## `lem:vacuum` at line 2931

The log supremum loss is at most Cfh. The linear lower bound on the mean is independent of the direct-image formula. The two-sided O(f) estimate uses that cited formula explicitly. The main proof uses the weaker bound f times x^30 and avoids the extra hypothesis.

- [`Colmez.ChosenBottom.Stage.PrincipalFrames.uniform_moved_bound`](ColmezArithmetic/BostLinearVacuum.lean)
- [`Colmez.Arch.moved_vacuum_bound`](ColmezArithmetic/ArchJet.lean)
- [`Colmez.Arch.vacuum_sq`](Colmez/ArchVacuum.lean)
- [`Colmez.Arch.packing_linear`](Colmez/ArchVacuum.lean)
- [`Colmez.ChosenBottom.Stage.mean_of_bounded_scale`](ColmezArithmetic/BostControl.lean)
- [`Colmez.ChosenBottom.Stage.mean_of_unit_readings`](ColmezArithmetic/BostUniform.lean)
- [`Colmez.ChosenBottom.Stage.PrincipalFrames.uniform_mean_lower`](ColmezArithmetic/BostLinearLower.lean)
- [`Colmez.ChosenBottom.Stage.PrincipalFrames.mean_linear_of_degree`](ColmezArithmetic/BostLinear.lean)

In Lemma 7.3, write $M$ for the mean of the logarithmic norms and set $f=[E : \mathbb{Q}]/2$. The estimate $M \geq -Cf$ and the uniform supremum estimate do not use the direct-image formula. The hypothesis [`P.Degree`](ColmezArithmetic/SeparationIntegralPrincipal.lean) gives an equality for $M$. With compatible induction, [`mean_linear_of_degree`](ColmezArithmetic/BostLinear.lean) then bounds $|M|$ by a constant times $f$. For the determinant argument, [`mean_of_unit_readings`](ColmezArithmetic/BostUniform.lean) gives the weaker estimate $|M| \leq f x^{30}$ for all sufficiently large $x$. See [its use in the tower](ColmezArithmetic/DirectTower.lean) and [the equality of the dimension with $f$](ColmezArithmetic/SeparationSizeProfile.lean).

## `lem:class-count` at line 2992

Finite codes bound the definite classes and the level index. Evaluation at representatives and the one-row Weyl dimension then bound the source and all intermediate class tuples.

- [`Colmez.Arch.maximal_classes_le`](ColmezArithmetic/ArchClasses.lean)
- [`Colmez.Arch.level_classes_le`](ColmezArithmetic/ArchClasses.lean)
- [`Colmez.Arch.class_count_exp`](ColmezArithmetic/ArchSource.lean)
- [`Colmez.Arch.finrank_level_le`](ColmezArithmetic/ArchSource.lean)
- [`Colmez.Arch.source_stack_exp`](ColmezArithmetic/ArchSource.lean)
- [`Colmez.Arch.classCoefficientCost_bound`](ColmezArithmetic/ArchBudget.lean)

## `prop:good` at line 3146

The integral coefficient expansion carries the edge saving through the chain. The proof bounds entries at the chosen simultaneous representatives, with an embedding-independent loss whose normalized sum tends to zero.

- [`Colmez.Local.Chain.Good.estimate`](ColmezArithmetic/LocalChain.lean)
- [`Colmez.ChosenBottom.Stage.good_estimate`](ColmezArithmetic/LocalStage.lean)
- [`Colmez.ChosenBottom.Stage.localColumns_of_expansions`](ColmezArithmetic/LocalColumns.lean)
- [`Colmez.Scales.primeLoss_bound`](Colmez/StageCosts.lean)
- [`Colmez.Scales.Windows.finite_loss`](Colmez/ScalesSequence.lean)

## `lem:schur` at line 3172

Simultaneous interpolation chooses one integral test for the entire family. Alternation supplies the determinant gain from the selected exits and the factorial estimate gives the digit loss.

- [`Colmez.Local.simultaneous_schur`](ColmezArithmetic/LocalSchur.lean)
- [`Colmez.Local.jet_alternation`](ColmezArithmetic/LocalAlternation.lean)
- [`Colmez.Local.ExitPlan.determinant`](ColmezArithmetic/LocalDeterminant.lean)
- [`Colmez.Local.schur_saving`](ColmezArithmetic/LocalSaving.lean)
- [`Colmez.Local.ExitPlan.schur`](ColmezArithmetic/LocalEstimate.lean)

## `lem:errors` at line 3185

The selected exits, the progression restriction on long collisions and the factorial losses give an explicit error that vanishes at and above the cutoff. The logarithmically weighted bound is proved before passage to the limit.

- [`Colmez.single_edge_of_schur`](Colmez/ThinPrimes.lean)
- [`Colmez.goodPrimeError_of_ge`](Colmez/ThinPrimes.lean)
- [`Colmez.goodPrimeError_log_sum_le`](Colmez/ThinPrimes.lean)
- [`Colmez.ChosenBottom.Stage.selected_collision`](ColmezArithmetic/LocalSelection.lean)
- [`Colmez.Scales.goodErrors_bound`](Colmez/ScalesErrors.lean)

## `lem:factors` at line 3308

After orienting the primitive direction, nonintegrality forces bidegree (p^h,1) and the corresponding Frobenius target. The factor is additive up to an integral unit and integral after scaling its argument by p.

- [`Colmez.Local.Good.oriented_direction`](ColmezArithmetic/GoodClassify.lean)
- [`Colmez.ChosenBottom.Stage.Ray.shape`](ColmezArithmetic/GoodRay.lean)
- [`Colmez.ChosenBottom.Stage.Ray.exit`](ColmezArithmetic/GoodRay.lean)
- [`Colmez.ChosenBottom.Stage.Ray.additive`](ColmezArithmetic/GoodRay.lean)
- [`Colmez.MatrixFactors.scaled_integral`](Colmez/MatrixFactors.lean)

## `lem:matrix` at line 3377

The congruences are coefficientwise in a truncated multivariable jet ring. They make the product of normalized frames, and then its standard translates, integral through the required degree.

- [`Colmez.MatrixCongruence.matrix_congruence`](Colmez/MatrixCongruence.lean)
- [`Colmez.MatrixCongruence.translated_sections`](Colmez/MatrixCongruence.lean)
- [`Colmez.MatrixCongruence.gamma_of_directions`](Colmez/MatrixCongruence.lean)
- [`Colmez.Local.Frame.integral_translated`](ColmezArithmetic/LocalFrame.lean)

## `lem:fixed-frame` at line 3649

The fixed-prime proof separates the marked bottom block from the other blocks. It preserves the marked radii, shrinks the remaining discs by a bounded scalar and proves integrality for the translated expansion.

- [`Colmez.Local.Fixed.single_integral`](ColmezArithmetic/FixedSingle.lean)
- [`Colmez.ChosenBottom.Stage.fixedData_of_geometry`](ColmezArithmetic/FixedGeometry.lean)
- [`Colmez.Local.Fixed.mixed_integral`](ColmezArithmetic/FixedMixed.lean)
- [`Colmez.Local.Fixed.Frame.integral`](ColmezArithmetic/FixedBlocks.lean)
- [`Colmez.Local.Fixed.Expansion.integral`](ColmezArithmetic/FixedTranslate.lean)
- [`Colmez.ChosenBottom.Stage.fixedDisc_of_data`](ColmezArithmetic/FixedDisc.lean)

## `prop:fixed` at line 3704

The complete local exit series dominates the truncated weight, also at ramified primes. The chain estimate charges the extra radii and digit losses, whose normalized total over the fixed primes tends to zero.

- [`Colmez.Local.fixed_multiplier`](ColmezArithmetic/LocalFixed.lean)
- [`Colmez.Local.exit_le_of_sum`](ColmezArithmetic/LocalFixedChain.lean)
- [`Colmez.Local.Chain.fixed`](ColmezArithmetic/LocalFixedChain.lean)
- [`Colmez.ChosenBottom.Stage.fixed_estimate`](ColmezArithmetic/LocalStage.lean)
- [`Colmez.Scales.fixedErrors_bound`](Colmez/ScalesErrors.lean)

## `lem:ordinary` at line 3742

Integral theta translations and a ring stable under differentiation give ordinary Schur entries without digit loss. Integral coefficient sums and products preserve this bound, including at the auxiliary level.

- [`Colmez.Local.ThetaLift.signed_finite`](ColmezArithmetic/GoodThetaCM.lean)
- [`Colmez.Local.FrameReading.integral_translate`](ColmezArithmetic/GoodLocalTheta.lean)
- [`Colmez.ChosenBottom.Stage.ordinary_family`](ColmezArithmetic/OrdinarySections.lean)
- [`Colmez.Local.Family.ordinary_of_sections`](ColmezArithmetic/OrdinaryRing.lean)
- [`Colmez.Local.DifferentialRing.schur_le`](ColmezArithmetic/LocalEstimate.lean)
- [`Colmez.Local.Chain.integral`](ColmezArithmetic/LocalChain.lean)

## `prop:terminal` at line 3794

The discrete formulation gives the sublattice and its length. The geometric application uses two clearing matrices over the split valuation rings, with determinant cost bounded by the source dimension times mfb and entry loss 2mfb.

- [`Colmez.terminal_index`](Colmez/EvaluationIndex.lean)
- [`Colmez.terminal_lattice`](Colmez/EvaluationTerminal.lean)
- [`Colmez.Terminal.weighted_steps`](ColmezArithmetic/TerminalValuation.lean)
- [`Colmez.Terminal.adelic_matrix`](ColmezArithmetic/TerminalAdelicMatrix.lean)
- [`Colmez.ChosenBottom.Stage.splitLists_clearing`](ColmezArithmetic/StageSplitTest.lean)
- [`Colmez.ChosenBottom.Stage.direct_clearing`](ColmezArithmetic/StageDirect.lean)

## `lem:direct` at line 3915

The last-column Fourier expansion costs one factor of N per output row and place. The proof bounds the translated modes and keeps their denominators in the direct chain, bypassing a separate operator-norm statement in both gauges.

- [`Colmez.Terminal.direct_fourier`](ColmezArithmetic/TerminalColumnMatrix.lean)
- [`Colmez.ChosenBottom.Stage.edge_fourier`](ColmezArithmetic/StageColumnMode.lean)
- [`Colmez.Terminal.entry_estimate`](ColmezArithmetic/TerminalEntryEstimate.lean)
- [`Colmez.column_lift_padic_le`](Colmez/EvaluationFourier.lean)
- [`Colmez.ChosenBottom.Stage.columnRank_le`](ColmezArithmetic/StageColumnMode.lean)

## `lem:glue` at line 4016

The split lift law on the trace kernel gives a common scalar for the translated tensor sum. Its primitive-vector counts, pair factors and commutation factors give the mfb valuation loss.

- [`Colmez.Terminal.glued_eq`](ColmezArithmetic/TerminalGlue.lean)
- [`Colmez.ChosenBottom.Stage.stage_glue`](ColmezArithmetic/StageGluing.lean)
- [`Colmez.ChosenBottom.Stage.theta_sum_glue`](ColmezArithmetic/StageThetaFamily.lean)
- [`Colmez.ChosenBottom.Stage.family_of_theta`](ColmezArithmetic/StageThetaFamily.lean)
- [`Colmez.ChosenBottom.Stage.pairingScalar_norm`](ColmezArithmetic/StageGluing.lean)
- [`Colmez.ChosenBottom.Stage.commutation_norm`](ColmezArithmetic/StageCharacter.lean)
- [`Colmez.glued_scalar_norm_le`](Colmez/EvaluationFourier.lean)

## `lem:adapted` at line 4080

Joint level invariance permits a class sum after the up operator. The mode estimates, common scalar and final restriction give the 2mfb valuation loss in the ordinary terminal gauge.

- [`Colmez.ChosenBottom.Stage.direct_fixed`](ColmezArithmetic/StageDirectFixed.lean)
- [`Colmez.ChosenBottom.Stage.afterUp_gauge`](ColmezArithmetic/StageJetPath.lean)
- [`Colmez.ChosenBottom.Stage.modes_give_sum`](ColmezArithmetic/StageModeIntegral.lean)
- [`Colmez.ChosenBottom.Stage.direct_of_jets`](ColmezArithmetic/StageJetIntegral.lean)
- [`Colmez.Arch.Restriction.restriction_direct`](ColmezArithmetic/TerminalFamily.lean)
- [`Colmez.DirectExpansion.norm_le`](Colmez/EvaluationTerminal.lean)

## `lem:determinant` at line 4173

Independent columns are evaluated at separating points. The product formula for the mixed Gram determinant allows different integral representatives at each place. The finite inequality retains explicit Stirling, level and loss terms, all tending to zero.

- [`Colmez.ChosenBottom.Stage.columns_of_images`](ColmezArithmetic/StageImages.lean)
- [`Colmez.exists_injective_evaluation`](Colmez/Evaluation.lean)
- [`Colmez.evaluation_product_formula_le`](Colmez/EvaluationProduct.lean)
- [`Colmez.normalized_image_bound`](Colmez/EvaluationPadic.lean)
- [`Colmez.ImageColumns.product`](Colmez/EvaluationWindow.lean)
- [`Colmez.ImageWindow.compare`](Colmez/FinalEstimate.lean)
- [`Colmez.EvaluatedWindows.imageSequence`](Colmez/ScalesColumns.lean)

## `lem:prime-sum` at line 4281

Newman’s Tauberian theorem replaces the manuscript’s prime-sum argument. Analyticity on the boundary line gives the limit Z(ψ,1) − γ − 1 after subtracting log Y.

- [`Colmez.weighted_sum_of_newman`](ColmezArithmetic/Newman.lean)
- [`Colmez.weighted_exit_sum`](Colmez/ThinPowers.lean)
- [`Colmez.tendsto_exit_weight_of_newman`](ColmezArithmetic/Newman.lean)
- [`Colmez.LineTheory.newman`](ColmezArithmetic/LineTheory.lean)
- [`Colmez.ChosenBottom.transferred_sign`](ColmezArithmetic/DirectEvaluation.lean)
