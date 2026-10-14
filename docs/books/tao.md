# Tao · 分析 II

[返回仓库首页](../../README.md#教材目录) · [三书实验报告](../three-book-experiment/report.md)

[整合后的教材源码](../../Books/Analysis2_Tao_2022) · [固定上游来源](https://github.com/optpku/ReasBook/tree/f9674e6420188b5921fdbff7917aaf0e10cfa8a0/ReasBook/Books/Analysis2_Tao_2022)

本批次选取 **100 项，100 项通过**；Lean 4.30.0。表格来自最终验收记录，不代表整本教材的完整覆盖率。

已记录 token：**633,172,211**；已知估算费用：**$58.64**。费用存在历史缺口，详见[统一计费口径](../three-book-experiment/report.md#用量与计费口径)。

验收提交：[`f123035`](https://github.com/wl-ma/ReasLib/commit/f123035ea71ea5ff48f1706cb0b69831fa8078cd)。源码链接浏览当前仓库版本；历史验收状态以固定提交和审计记录为准。

## 整合结果

保留教材声明 84 项、复用现有库 10 项、保留局部辅助声明 11 项、提升到 ReasLib 2 项。每项可包含多种决策，数量不能直接相加。

## 条目与来源

点击原声明查看教材文件；最终名称旁有文件链接时，表示记录了明确的归属文件。未记录归属文件的名称保持文本形式，不推断其位置。完整陈述、校验值及用量见 [items.json](../three-book-experiment/items.json)。

| 条目编号 | 原声明与教材源码 | 处理方式 | 最终声明与归属 |
|---|---|---|---|
| `C-c1b4d2c1576fe029fd4f33f4` | [`sum_neg_mul_eq_neg_sum_mul`](../../Books/Analysis2_Tao_2022/Chap01/section01_part1.lean) | 保留教材声明 | — |
| `C-9197ce1e450caca000e584c8` | [`continuous_sq_of_continuous`](../../Books/Analysis2_Tao_2022/Chap02/section01.lean) | 保留教材声明 | — |
| `C-be3adf88870e844f601e7762` | [`helperForProp_3_1_unpuncturedEpsDelta_iff_punctured`](../../Books/Analysis2_Tao_2022/Chap03/section01.lean) | 保留教材声明 | — |
| `C-b816b5463674c397ef1bbd91` | [`FormalPowerSeriesCenteredAt.radiusOfConvergence_eq_ofScalarsRadius`](../../Books/Analysis2_Tao_2022/Chap04/section01.lean) | 保留教材声明 | — |
| `C-1412e9ca00c280d3c27bb83d` | [`helperForExample_5_1_2_realToComplex_periodic`](../../Books/Analysis2_Tao_2022/Chap05/section01.lean) | 复用现有库 | `Function.Periodic.comp` |
| `C-791e2b168ae181b036b15261` | [`helperForLemma_6_1_additiveGroupIdentities`](../../Books/Analysis2_Tao_2022/Chap06/section01.lean) | 保留局部辅助声明 | — |
| `C-51afaec3db4baa8a886c6c3c` | [`exists_notMeasurableSet_real`](../../Books/Analysis2_Tao_2022/Chap07/Vitali.lean) | 保留教材声明 | — |
| `C-5f798b19920baf6e06e65a46` | [`helperForLemma_8_1_range_add_subset_image_prod`](../../Books/Analysis2_Tao_2022/Chap08/section01_part1.lean) | 保留教材声明 | — |
| `C-34bbb0cf1a770d99ce0fcb6f` | [`swapEndpointsOnUnitInterval_apply_simp`](../../Books/Analysis2_Tao_2022/Chap01/section01_part2.lean) | 保留教材声明 | `swapEndpointsOnUnitInterval_apply_simp` |
| `C-83e059121c0e4c2620d56193` | [`continuousAt_and_continuous_pairing_iff`](../../Books/Analysis2_Tao_2022/Chap02/section02.lean) | 保留教材声明 | — |
| `C-c9dc886ab5a63b26f316d09c` | [`tendsto_const_div_nat_atTop`](../../Books/Analysis2_Tao_2022/Chap03/section02.lean) | 保留教材声明 | — |
| `C-b8a8ed48974a4b0e46e7b283` | [`helperForProposition_4_2_1_absCube_eq_absRpowThree`](../../Books/Analysis2_Tao_2022/Chap04/section02_part1.lean) | 保留局部辅助声明 | `helperForProposition_4_2_1_absCube_eq_absRpowThree` |
| `C-b7173ab0be847e6132cfe1f0` | [`continuous_periodic_constOne`](../../Books/Analysis2_Tao_2022/Chap05/section02_part1.lean) | 保留教材声明 | — |
| `C-37e17b49beb6e5d12f9e966a` | [`helperForLemma_6_4_pointwise_absErrorRatio_eq_absQuotientSub`](../../Books/Analysis2_Tao_2022/Chap06/section02.lean) | 保留教材声明 | — |
| `C-0808814f7ad94e2a0723d957` | [`exists_lebesgue_measure_axioms`](../../Books/Analysis2_Tao_2022/Chap07/section01.lean) | 复用现有库 | [`MeasureTheory.Lebesgue.IsLebesgueMeasureAxioms`](../../ReasLib/MeasureTheory/Lebesgue.lean)<br>[`MeasureTheory.Lebesgue.exists_lebesgue_measure_axioms`](../../ReasLib/MeasureTheory/Lebesgue.lean) |
| `C-a7caf0ce6cb5030d14d5e2f6` | [`lebesgueIntegralNonnegSimple_add`](../../Books/Analysis2_Tao_2022/Chap08/section01_part2.lean) | 保留教材声明 | — |
| `C-2bdd236221d33f4a11ea7e9e` | [`isInteriorPoint_iff_mem_interior`](../../Books/Analysis2_Tao_2022/Chap01/section02.lean) | 保留教材声明 | — |
| `C-959b6ce13a14cd429113ff9c` | [`continuous_maps_preserve_compactness`](../../Books/Analysis2_Tao_2022/Chap02/section03.lean) | 复用现有库 | `IsCompact.image` |
| `C-d377687208031d92309bfe47` | [`uniformLimit_continuousAt`](../../Books/Analysis2_Tao_2022/Chap03/section03.lean) | 保留教材声明 | — |
| `C-20337a80a32bb668eaff6de0` | [`helperForProposition_4_2_3_notAnalyticAt_zero_abs`](../../Books/Analysis2_Tao_2022/Chap04/section02_part2.lean) | 保留教材声明 | `analyticWithinAt_subtypeExtension_of_isRealAnalyticAt`<br>`isRealAnalyticAt_of_analyticWithinAt_subtypeExtension`<br>`iteratedDerivativeSub_eq_intervalRestriction` |
| `C-0950120779ff2e98d04bfaee` | [`periodicInnerProduct_linearity_first`](../../Books/Analysis2_Tao_2022/Chap05/section02_part2.lean) | 保留教材声明 | — |
| `C-d0245b3e7f8f99d946e3738f` | [`helperForLemma_6_6_zero_mem_directionConstraint`](../../Books/Analysis2_Tao_2022/Chap06/section03_part1.lean) | 保留教材声明 | — |
| `C-1a570e93cc60ecafbf5a3fc5` | [`boxOuterMeasureCoverCost_empty`](../../Books/Analysis2_Tao_2022/Chap07/section02_part1.lean) | 保留教材声明 | — |
| `C-69518ed103577b7eda2284d1` | [`helperForProposition_8_3_1_integralOver_eq_setLIntegral`](../../Books/Analysis2_Tao_2022/Chap08/section02_part1.lean) | 保留教材声明 | — |
| `C-4323b993e04ac247b41003ea` | [`helperForProposition_1_18_preimage_inter_eq`](../../Books/Analysis2_Tao_2022/Chap01/section03.lean) | 复用现有库 | `Subtype.preimage_coe_inter_self` |
| `C-4171732c252dbf03547b0795` | [`helperForTheorem_2_8_isDisconnectedMetricSpace_iff_not_isPreconnected_univ`](../../Books/Analysis2_Tao_2022/Chap02/section04.lean) | 保留教材声明 | `isDisconnectedMetricSpace_iff_not_isPreconnected_univ` |
| `C-79d42dbf33839477c80bb4ea` | [`doubleOnUnitInterval_bounded`](../../Books/Analysis2_Tao_2022/Chap03/section04.lean) | 保留教材声明 | — |
| `C-14891e87d8aca308c6016f83` | [`helperForProposition_4_2_6_contDiff_shiftedMonomial_constMul`](../../Books/Analysis2_Tao_2022/Chap04/section02_part3.lean) | 保留教材声明 | — |
| `C-4180203c47bceffc8348f849` | [`fourierCharacter_formula_continuous_periodic`](../../Books/Analysis2_Tao_2022/Chap05/section03.lean) | 保留教材声明 | `fourierCharacter_formula_continuous_periodic` |
| `C-ed6dff8563cd2b5fc119f409` | [`helperForLemma_6_6_target_tendsto_of_zero_directionalValue`](../../Books/Analysis2_Tao_2022/Chap06/section03_part2.lean) | 保留教材声明 | `helperForLemma_6_6_target_tendsto_of_zero_directionalValue` |
| `C-dd254d81ce549860cd275f01` | [`helperForProposition_7_2_closedBox_outer_le_thickened`](../../Books/Analysis2_Tao_2022/Chap07/section02_part2.lean) | 保留教材声明 | — |
| `C-3586c7fee5985677643ef05e` | [`helperForTheorem_8_3_not_diophantineExponent_of_rat`](../../Books/Analysis2_Tao_2022/Chap08/section02_part2.lean) | 保留教材声明 | `not_diophantineExponent_iff_forall_pos`<br>`ae_isDiophantineReal_of_diophantineExponent_gt_one`<br>`volume_not_isDiophantineReal_zero_of_diophantineExponent_gt_one`<br>`volume_not_isDiophantineReal_zero_of_full_measure_pair`<br>`volume_not_isDiophantineReal_zero_of_full_measure_pair_two`<br>`full_measure_pair_two_of_universal_exponent_claim`<br>`ae_isDiophantineReal_of_universal_exponent_claim`<br>`volume_not_isDiophantineReal_zero_of_universal_exponent_claim`<br>`full_measure_pair_iff_volume_complement_zero`<br>`target_pair_and_ae_isDiophantineReal_of_null_complement`<br>`target_pair_iff_target_pair_and_ae_isDiophantineReal`<br>`positive_lower_bound_for_denominators_nonrat`<br>`prop_8_8_exists_noncommuting_limit_and_series` |
| `C-2077d0c1d1314496e2c89730` | [`tendsto_subseq_of_tendsto`](../../Books/Analysis2_Tao_2022/Chap01/section04_part1.lean) | 保留教材声明 | — |
| `C-3f5362bb764e78b979803338` | [`cocountable_isOpen_univ`](../../Books/Analysis2_Tao_2022/Chap02/section05.lean) | 提升到 ReasLib | [`IsCocountableOpen`](../../ReasLib/Topology/Cocountable.lean)<br>[`cocountable_isOpen_univ`](../../ReasLib/Topology/Cocountable.lean)<br>[`cocountable_isOpen_inter`](../../ReasLib/Topology/Cocountable.lean)<br>[`cocountable_isOpen_sUnion`](../../ReasLib/Topology/Cocountable.lean)<br>[`cocountableTopology`](../../ReasLib/Topology/Cocountable.lean) |
| `C-5e35fe3ce6656181732849d8` | [`example351_f_apply`](../../Books/Analysis2_Tao_2022/Chap03/section05.lean) | 保留教材声明 | — |
| `C-7652a1e4b0f187f85fe7d0bf` | [`shifted_coefficients_norm_le_of_subradius`](../../Books/Analysis2_Tao_2022/Chap04/section02_part4.lean) | 保留教材声明 | — |
| `C-7651e9078eeb519f334feb86` | [`helperForTheorem_5_4_1_dense_span_witness`](../../Books/Analysis2_Tao_2022/Chap05/section04_part1.lean) | 保留教材声明 | — |
| `C-92409d8db3b46d07f153adb5` | [`helperForTheorem_6_1_candidateFDeriv_apply`](../../Books/Analysis2_Tao_2022/Chap06/section03_part3.lean) | 保留教材声明 | — |
| `C-5dd3d388480aea87250cf322` | [`proposition_7_5`](../../Books/Analysis2_Tao_2022/Chap07/section02_part3.lean) | 保留局部辅助声明、保留教材声明 | `proposition_7_5`<br>`productSlice_zero_of_rightCoverCostZero`<br>`productSlice_zero_of_leftCoverCostZero`<br>`productSlice_zero_of_rightZero`<br>`productSlice_zero_of_leftZero` |
| `C-31dbd1aab07a58c6bc43534a` | [`helperForProposition_8_9_posPart_nonneg`](../../Books/Analysis2_Tao_2022/Chap08/section03.lean) | 保留教材声明 | — |
| `C-6705838f65822bc954f27f73` | [`helperForTheorem_1_4_subseq_tendsto`](../../Books/Analysis2_Tao_2022/Chap01/section04_part2.lean) | 保留教材声明 | — |
| `C-6b4c5315c4614cc8e4c5fabd` | [`helperForTheorem_2_1_openImage_iff_continuousAt`](../../Books/Analysis2_Tao_2022/Chap02/section01.lean) | 保留教材声明 | — |
| `C-78bfef5a6dab63f56935abb2` | [`helperForTheorem_3_6_eventually_norm_sub_le_on_uIoc`](../../Books/Analysis2_Tao_2022/Chap03/section06.lean) | 保留教材声明 | — |
| `C-0e6bc7cc415018133da9e2a7` | [`helperForLemma_4_3_1_stepIdentity`](../../Books/Analysis2_Tao_2022/Chap04/section03.lean) | 保留教材声明 | `helperForLemma_4_3_1_notSummable_weightedForwardDiff_of_explicitData`<br>`helperForLemma_4_3_1_explicitWeightedForwardDiff_partialSums_tendsto` |
| `C-f450f0b64b38a794dca8d117` | [`helperForLemma_5_4_6_fejer_isTrig`](../../Books/Analysis2_Tao_2022/Chap05/section04_part2.lean) | 保留教材声明 | — |
| `C-14ef5dc1b6bdf71555e3ef9b` | [`helperForTheorem_6_2_fderiv_data_from_6_1`](../../Books/Analysis2_Tao_2022/Chap06/section03_part4.lean) | 保留局部辅助声明、保留教材声明 | — |
| `C-ae208cd78b2b0900d3f703ac` | [`proposition_7_8`](../../Books/Analysis2_Tao_2022/Chap07/section02_part4.lean) | 保留教材声明 | `proposition_7_8` |
| `C-2614cdc724f85da9bd0379e3` | [`helperForProposition_8_13_integrableOn_of_riemann`](../../Books/Analysis2_Tao_2022/Chap08/section04.lean) | 保留教材声明 | — |
| `C-9186510d61df43438686d261` | [`isSequentiallyCompact_iff_isSeqCompact`](../../Books/Analysis2_Tao_2022/Chap01/section05.lean) | 保留教材声明 | — |
| `C-2c52287b0fbb1d9f96806323` | [`continuous_real_operations_and_scalar_mul`](../../Books/Analysis2_Tao_2022/Chap02/section02.lean) | 保留教材声明 | — |
| `C-badbbead31cf0967d1422f29` | [`helperForProposition_3_19_eventually_inv_sqrt_lt`](../../Books/Analysis2_Tao_2022/Chap03/section07_part1.lean) | 保留局部辅助声明 | — |
| `C-480024d5d669eaf1393d414f` | [`helperForTheorem_4_4_1_absSummable_seriesTerm_at_point`](../../Books/Analysis2_Tao_2022/Chap04/section04.lean) | 保留教材声明 | — |
| `C-c115da200d028a0e2b3d3f32` | [`helperForTheorem_5_5_1_hasSum_fourier_series_toLp`](../../Books/Analysis2_Tao_2022/Chap05/section05.lean) | 保留教材声明 | — |
| `C-cfbb5a6822f4f7669adacb06` | [`severalVariableCalculus_chainRule`](../../Books/Analysis2_Tao_2022/Chap06/section04_part1.lean) | 保留教材声明 | `matrixIdentity_of_fderivWithin_comp`<br>`matrixIdentity_iff_fderivWithin_comp`<br>`hasFDerivWithinAt_comp_of_selectedWithinDerivatives`<br>`eq_of_two_hasFDerivWithinAt_of_uniqueDiff`<br>`hasFDerivWithinAt_canonicity_of_uniqueDiff`<br>`fderivWithin_comp_of_twoWitnesses_and_canonicity`<br>`fderivWithin_comp_of_uniqueDiff_from_selectedDerivs`<br>`matrixIdentity_of_uniqueDiff_mainHypotheses`<br>`fderivWithin_comp_of_hasFDerivWithinAt_zero`<br>`fderivWithin_comp_of_uniqueDiff_or_hasFDerivWithinAt_zero`<br>`matrixIdentity_of_hasFDerivWithinAt_zero`<br>`fderivWithin_comp_of_hasFDerivWithinAt_zero_right`<br>`matrixIdentity_of_hasFDerivWithinAt_zero_right`<br>`fderivWithin_eq_choose_of_not_hasFDerivWithinAt_zero`<br>`hasFDerivWithinAt_comp_of_selectedDerivs_of_eq_choose`<br>`hasFDerivWithinAt_comp_of_selectedDerivs_of_not_zero`<br>`twoHasFDerivWithinAt_witnesses_of_not_hasFDerivWithinAt_zero`<br>`hasFDerivWithinAt_selectedWitness_of_not_zero`<br>`hasFDerivWithinAt_compWitness_of_not_zero`<br>`fderivWithin_ne_zero_of_not_hasFDerivWithinAt_zero`<br>`matrixIdentity_of_not_uniqueDiff_from_fderivWithin_comp`<br>`matrixIdentity_of_hasFDerivWithinAt_zero_and_comp_eq_zero`<br>`fderivWithin_comp_of_not_zeroDeriv_and_canonicity`<br>`fderivWithin_comp_of_canonicity_by_zeroFallbackSplit`<br>`matrixIdentity_of_not_uniqueDiff_nonzero_and_canonicity`<br>`matrixIdentity_of_not_uniqueDiff_of_canonicity`<br>`matrixIdentity_of_not_uniqueDiff_nonzeroFallbacks_reduced`<br>`matrixIdentity_of_not_uniqueDiff_nonzeroFallbacks`<br>`matrixIdentity_of_witnessForm_and_canonicity` |
| `C-e5a5925d21a2e1a1c16f472c` | [`helperForProposition_7_12_nullMeasurable_implies_isCaratheodory`](../../Books/Analysis2_Tao_2022/Chap07/section03_part1.lean) | 保留教材声明 | — |
| `C-5c2daffdd76aac7dd8efdc1e` | [`helperForTheorem_8_6_integrable_of_absIntegrable`](../../Books/Analysis2_Tao_2022/Chap08/section05.lean) | 保留教材声明 | — |
| `C-ce2e1239bc4cd776cb7c6cd6` | [`sum_neg_sq_eq_sum_sq`](../../Books/Analysis2_Tao_2022/Chap01/section01_part1.lean) | 保留教材声明 | `sum_neg_sq_eq_sum_sq` |
| `C-ca6fc47d49e82120e18aee20` | [`helperForProposition_2_15_abs_bound`](../../Books/Analysis2_Tao_2022/Chap02/section03.lean) | 保留教材声明 | — |
| `C-127ef4be74f97f8cb46562e5` | [`uniformLimit_of_summable_deriv_supNorm`](../../Books/Analysis2_Tao_2022/Chap03/section07_part2.lean) | 保留教材声明 | — |
| `C-b1a539692b001fbd79c650d5` | [`naturalLog_inverse_exp`](../../Books/Analysis2_Tao_2022/Chap04/section05_part1.lean) | 保留局部辅助声明、保留教材声明 | `alt_harmonic_summable_imp_harmonic_summable`<br>`not_summable_alt_harmonic`<br>`not_alt_harmonic_summable_and_tsum_log2`<br>`alt_harmonic_conj_imp_partial_sums_log2`<br>`alt_harmonic_conj_forces_limit_log2` |
| `C-ebdb6cb2cc9211ee90344fe5` | [`helperForExample_5_1_2_base_periodic_trig_exp`](../../Books/Analysis2_Tao_2022/Chap05/section01.lean) | 保留教材声明 | — |
| `C-50b3d677d500b12c50926ff4` | [`helperForTheorem_6_4_matrixForm_chainRule_matrixIdentity_of_not_uniqueDiff_of_assumedCanonicity`](../../Books/Analysis2_Tao_2022/Chap06/section04_part2.lean) | 保留教材声明 | `matrixIdentity_of_assumedCanonicity` |
| `C-3f0307b576e3571889f9f60c` | [`helperForProposition_7_12_exists_strictSplitWitness_for_volumeOuterMeasure_of_exists_fixedIcc_strictSplitWitness`](../../Books/Analysis2_Tao_2022/Chap07/section03_part2.lean) | 保留教材声明 | `exists_splitWitness_of_exists_IccSplit` |
| `C-bb922dd3e1a8286398735f56` | [`helperForLemma_8_1_range_add_finite`](../../Books/Analysis2_Tao_2022/Chap08/section01_part1.lean) | 保留教材声明 | — |
| `C-8574ea1b93bf89b006fce93f` | [`oneOverNatSeqInUnitInterval_coe_succ_and_interior`](../../Books/Analysis2_Tao_2022/Chap01/section01_part2.lean) | 保留教材声明 | — |
| `C-dc5faeac1596335e2eb8afaf` | [`helperForTheorem_2_8_isConnectedMetricSpace_iff_isConnected_univ`](../../Books/Analysis2_Tao_2022/Chap02/section04.lean) | 保留教材声明 | — |
| `C-3772b27316f4628269694141` | [`helperForExample_3_8_2_eval_witness`](../../Books/Analysis2_Tao_2022/Chap03/section08.lean) | 保留教材声明 | — |
| `C-5c32fbc0df4a3e37171d0d9d` | [`helperForProposition_4_5_3_factorial_lower_bound_nat`](../../Books/Analysis2_Tao_2022/Chap04/section05_part2.lean) | 保留教材声明 | — |
| `C-009bdb741c4ef67b8abf6172` | [`continuous_periodic_expTwoPiI`](../../Books/Analysis2_Tao_2022/Chap05/section02_part1.lean) | 保留教材声明 | — |
| `C-16f837fc349a7586d9ddc90b` | [`helperForProposition_6_10_gradientProduct_pointwiseIdentity`](../../Books/Analysis2_Tao_2022/Chap06/section04_part3.lean) | 保留局部辅助声明 | — |
| `C-9d8e613f1a1a020f98226324` | [`lastCoordinateIndex_lt`](../../Books/Analysis2_Tao_2022/Chap07/section04.lean) | 保留教材声明、复用现有库 | `Nat.sub_one_lt` |
| `C-4026e63b921bf6b0a7b6dead` | [`lebesgueIntegralNonnegSimple_constMul`](../../Books/Analysis2_Tao_2022/Chap08/section01_part2.lean) | 保留教材声明 | — |
| `C-caba03c4f79f885d715f643e` | [`isExteriorPoint_iff_mem_interior_compl`](../../Books/Analysis2_Tao_2022/Chap01/section02.lean) | 保留教材声明 | — |
| `C-762e90e509b2036d1cdbfb93` | [`cocountable_isOpen_inter`](../../Books/Analysis2_Tao_2022/Chap02/section05.lean) | 复用现有库 | [`cocountable_isOpen_inter`](../../ReasLib/Topology/Cocountable.lean) |
| `C-bfd1bd8fb80836dc0ce27c13` | [`helperForProp_3_1_continuousAt_iff_punctured`](../../Books/Analysis2_Tao_2022/Chap03/section01.lean) | 保留教材声明 | — |
| `C-618d4eb75b4e5ac5a0312cbc` | [`complexNumbers_exists_real_imag`](../../Books/Analysis2_Tao_2022/Chap04/section06.lean) | 复用现有库 | `Complex.re_add_im` |
| `C-6cd0d7bd5c98995f25c7ca5d` | [`helperForLemma_5_2_5d_star_swap`](../../Books/Analysis2_Tao_2022/Chap05/section02_part2.lean) | 保留局部辅助声明 | — |
| `C-a7e0caf8935850836c585664` | [`clairaut_mixed_partials_within`](../../Books/Analysis2_Tao_2022/Chap06/section05.lean) | 保留教材声明、提升到 ReasLib | [`clairaut_mixed_partials_within`](../../ReasLib/Analysis/Calculus/Clairaut.lean) |
| `C-b751e987af48dc430d8f01ec` | [`continuous_preimage_borel_nullMeasurable`](../../Books/Analysis2_Tao_2022/Chap07/section05_part1.lean) | 复用现有库 | [`MeasureTheory.continuous_preimage_borel_nullMeasurable`](../../ReasLib/MeasureTheory/MeasurableFunction.lean) |
| `C-e3fd297a68916980e0fa6f0d` | [`helperForProposition_8_3_1_setLIntegral_eq_zero_iff_aeOn`](../../Books/Analysis2_Tao_2022/Chap08/section02_part1.lean) | 复用现有库 | `MeasureTheory.setLIntegral_eq_zero_iff` |
| `C-9e2d68a6621e64587444b2f5` | [`helperForProposition_1_18_eq_inter_of_preimage_eq`](../../Books/Analysis2_Tao_2022/Chap01/section03.lean) | 保留教材声明 | — |
| `C-65806c10b2f99292a8338567` | [`continuity_preserves_convergence`](../../Books/Analysis2_Tao_2022/Chap02/section01.lean) | 保留教材声明 | `Analysis2_Tao_2022.Chap02.section01.continuity_preserves_convergence`<br>`Analysis2_Tao_2022.Chap02.section01.helperForTheorem_2_1_openImage_iff_continuousAt` |
| `C-505c6600965994ff6410c057` | [`helperForExample_3_2_4_abs_lt_one_of_nonneg_of_lt_one`](../../Books/Analysis2_Tao_2022/Chap03/section02.lean) | 保留教材声明 | — |
| `C-203fc3b30df9228de68def5e` | [`complex_trigonometric_function_definitions`](../../Books/Analysis2_Tao_2022/Chap04/section07_part1.lean) | 保留教材声明 | — |
| `C-e9297255bd978cc2000125a2` | [`fourierCharacter_apply`](../../Books/Analysis2_Tao_2022/Chap05/section03.lean) | 保留教材声明 | — |
| `C-61b1ad1e241b560c7e2d595c` | [`definition_6_13`](../../Books/Analysis2_Tao_2022/Chap06/section06_part1.lean) | 保留教材声明、复用现有库 | [`IsContraction`](../../ReasLib/Analysis/MetricSpace/Contraction.lean)<br>[`IsStrictContraction`](../../ReasLib/Analysis/MetricSpace/Contraction.lean)<br>[`IsContractionConstant`](../../ReasLib/Analysis/MetricSpace/Contraction.lean) |
| `C-1d6e42d93b2cc64f9f9ac367` | [`helperForTheorem_7_3_coordinateFunctions_of_isLebesgueMeasurableFunction`](../../Books/Analysis2_Tao_2022/Chap07/section05_part2.lean) | 保留教材声明 | `isLebesgueMeasurableFunction_iff_coords_of_pos_or_nullMeasurableSet`<br>`helperForTheorem_7_3_target_zeroCod_iff_measurable`<br>`helperForTheorem_7_3_not_measurable_zeroCod_of_not_null`<br>`helperForTheorem_7_3_coordwise_and_not_measurable_zeroCod_of_not_null`<br>`helperForTheorem_7_3_reverse_zeroCod_iff_false_of_not_null`<br>`helperForTheorem_7_3_false_of_reverse_zeroCod_and_not_null`<br>`helperForTheorem_7_3_goal_zeroCod_iff_nullMeasurable_of_coordHyp`<br>`helperForTheorem_7_3_not_nullMeasurable_not_deriv_from_zeroCod_coords`<br>`helperForTheorem_7_3_target_zeroCod_not_iff_of_not_null`<br>`helperForTheorem_7_3_exists_counterexample_zeroCod_of_not_null`<br>`helperForTheorem_7_3_exists_coordwise_not_meas_zeroCod_of_not_null`<br>`helperForTheorem_7_3_nullMeasurable_of_coordHyp_and_reverse_zeroCod`<br>`helperForTheorem_7_3_false_of_not_null_and_coordHyp_and_reverse_zeroCod`<br>`helperForTheorem_7_3_measurable_zeroCod_of_coordHyp_and_nullMeas`<br>`helperForTheorem_7_3_not_measurable_zeroCod_of_coordHyp_and_not_null`<br>`helperForTheorem_7_3_nullMeasurable_of_coords_zeroCod`<br>`helperForTheorem_7_3_reverse_goal_zeroCod_iff_nullMeas_from_coordHyp` |
| `C-191cdc85c98b9489aa5f5717` | [`helperForTheorem_8_3_rat_mem_complement`](../../Books/Analysis2_Tao_2022/Chap08/section02_part2.lean) | 保留教材声明 | — |
| `C-9c20d0dc05cacbf3159cc71e` | [`isLimitPointSeqFrom_iff`](../../Books/Analysis2_Tao_2022/Chap01/section04_part1.lean) | 保留教材声明 | `isLimitPointSeqFrom_iff` |
| `C-c7a500b5221dad154271d781` | [`helperForTheorem_2_4_continuousAt_const_mul`](../../Books/Analysis2_Tao_2022/Chap02/section02.lean) | 保留教材声明 | — |
| `C-a2a740d1d5a145028ec441dd` | [`uniformLimit_continuous`](../../Books/Analysis2_Tao_2022/Chap03/section03.lean) | 保留教材声明 | `Analysis2_Tao_2022.Chap03.section03.uniformLimit_continuous` |
| `C-965e2607081ae840e37cc23a` | [`helperForTheorem_4_7_9_sin_shift_half_firstPositiveSineZero_eq_cos`](../../Books/Analysis2_Tao_2022/Chap04/section07_part2.lean) | 保留教材声明 | `hasSum_alternating_inv_odd_pi_div_four_conditional`<br>`firstPositiveSineZero_eq_four_mul_conditional_tsum_alternating_inv_odd`<br>`firstPositiveSineZero_eq_zero_of_eq_four_mul_tsum_alternating_inv_odd`<br>`not_firstPositiveSineZero_eq_four_mul_tsum_alternating_inv_odd` |
| `C-043fd76f5c2fe5256f27c6d2` | [`helperForTheorem_5_4_1_span_element_has_finsupp_expansion`](../../Books/Analysis2_Tao_2022/Chap05/section04_part1.lean) | 保留教材声明 | — |
| `C-3816ca3eb7a5be86a355ad00` | [`origin_mem_ball_origin_of_pos`](../../Books/Analysis2_Tao_2022/Chap06/section06_part2.lean) | 保留教材声明 | — |
| `C-65a9d5ad09837549b3e0fcfb` | [`helperForLemma_7_12_isOpen_image_preimage_subtypeVal`](../../Books/Analysis2_Tao_2022/Chap07/section05_part3.lean) | 保留教材声明 | — |
| `C-e5c736b7fa10d13b9e65ad1c` | [`helperForProposition_8_9_negPart_nonneg`](../../Books/Analysis2_Tao_2022/Chap08/section03.lean) | 保留局部辅助声明 | — |
| `C-47ed04d20748048a5562f0ae` | [`completionViaFormalLimits_completeSpace`](../../Books/Analysis2_Tao_2022/Chap01/section04_part2.lean) | 保留局部辅助声明、保留教材声明 | — |
| `C-50a4f4adf49454fec1a0cbd5` | [`helperForProposition_2_15_exists_argmax_argmin`](../../Books/Analysis2_Tao_2022/Chap02/section03.lean) | 保留教材声明 | — |
| `C-217f15f8c6f5678a3655fe12` | [`tripleOnUnitInterval_bounded`](../../Books/Analysis2_Tao_2022/Chap03/section04.lean) | 保留教材声明 | — |
| `C-98c0322f5a46a687d651195d` | [`helperForProposition_4_7_14_gridBracket_by_floor`](../../Books/Analysis2_Tao_2022/Chap04/section07_part3.lean) | 保留局部辅助声明 | — |
