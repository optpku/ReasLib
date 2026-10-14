# Lebl · 实分析 I

[返回仓库首页](../../README.md#教材目录) · [三书实验报告](../three-book-experiment/report.md)

[整合后的教材源码](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025) · [固定上游来源](https://github.com/optpku/ReasBook/tree/f9674e6420188b5921fdbff7917aaf0e10cfa8a0/ReasBook/Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025)

本批次选取 **100 项，100 项通过**；Lean 4.30.0。表格来自最终验收记录，不代表整本教材的完整覆盖率。

已记录 token：**414,842,926**；已知估算费用：**$40.00**。费用存在历史缺口，详见[统一计费口径](../three-book-experiment/report.md#用量与计费口径)。

验收提交：[`f123035`](https://github.com/wl-ma/ReasLib/commit/f123035ea71ea5ff48f1706cb0b69831fa8078cd)。源码链接浏览当前仓库版本；历史验收状态以固定提交和审计记录为准。

## 整合结果

保留教材声明 94 项、提升到 ReasLib 3 项、复用现有库 6 项、保留局部辅助声明 4 项。每项可包含多种决策，数量不能直接相加。

## 条目与来源

点击原声明查看教材文件；最终名称旁有文件链接时，表示记录了明确的归属文件。未记录归属文件的名称保持文本形式，不推断其位置。完整陈述、校验值及用量见 [items.json](../three-book-experiment/items.json)。

| 条目编号 | 原声明与教材源码 | 处理方式 | 最终声明与归属 |
|---|---|---|---|
| `C-5bb5849f172330c4d85bedeb` | [`principle_of_induction`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap00/section03_part2.lean) | 保留教材声明 | `principle_of_induction` |
| `C-511e9b9373f6f3be68adcb6a` | [`OrderedSet.toStrictTotalOrder`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap01/section01.lean) | 保留教材声明 | — |
| `C-35637ed0a993ff81f8f6af9f` | [`real_mem_closedBall_0_iff_abs_le`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap02/section01.lean) | 保留教材声明 | — |
| `C-26a78c0123bed26b151699f3` | [`isClusterPoint_iff_mem_closure_diff`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap03/section01.lean) | 保留教材声明 | — |
| `C-8cc60b6efebe853abe037f45` | [`differentiableAtOn_iff_hasDerivAt`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap04/section01.lean) | 保留教材声明 | — |
| `C-b2f2823341aa48c4aa79daa8` | [`lower_upper_sum_bounds`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap05/section01.lean) | 保留教材声明、提升到 ReasLib | [`IntervalPartition`](../../ReasLib/Analysis/OneVariable/Darboux.lean)<br>[`IntervalPartition.delta`](../../ReasLib/Analysis/OneVariable/Darboux.lean)<br>[`lowerTag`](../../ReasLib/Analysis/OneVariable/Darboux.lean)<br>[`upperTag`](../../ReasLib/Analysis/OneVariable/Darboux.lean)<br>[`lowerDarbouxSum`](../../ReasLib/Analysis/OneVariable/Darboux.lean)<br>[`upperDarbouxSum`](../../ReasLib/Analysis/OneVariable/Darboux.lean)<br>[`lower_upper_sum_bounds`](../../ReasLib/Analysis/OneVariable/Darboux.lean) |
| `C-dd57e07da054237e0b629aee` | [`pointwiseConverges_iff_abs_sub_lt`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap06/section01.lean) | 保留教材声明 | — |
| `C-d3fc9263e0872293db29408e` | [`metricSpace_metricAxioms`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap07/section01.lean) | 保留教材声明 | — |
| `C-586be14bad7ac6b7b8e7e288` | [`cartesianProductElementCollection_eq`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap00/section03_part3.lean) | 保留教材声明 | — |
| `C-fb5792b1b8b3999f3eb117fe` | [`real_exists_complete_ordered_field`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap01/section02.lean) | 保留教材声明、复用现有库 | `ConditionallyCompleteLinearOrderedField.inducedOrderRingIso` |
| `C-6cfa16d0184caa83d17171e6` | [`squeeze_converges`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap02/section02.lean) | 保留教材声明 | — |
| `C-3a028c2c55bd99305d33df9a` | [`continuousAtInSet_iff`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap03/section02.lean) | 保留教材声明 | — |
| `C-00d494bc53c116b0eb0b15b1` | [`relativeMaxOn_iff_isLocalMaxOn`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap04/section02.lean) | 保留教材声明 | — |
| `C-17747fdc3a217a4d0b4c9998` | [`intervalPartition_three_points`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap05/section02_part1.lean) | 提升到 ReasLib | [`intervalPartition_three_points`](../../ReasLib/Analysis/OneVariable/Darboux.lean) |
| `C-2f6ae8f5abb8f2c898ea873e` | [`example6_2_1_fn_continuous`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap06/section02.lean) | 保留教材声明 | — |
| `C-94ee794bdd1e0be9fcdd73ec` | [`openBall_eq_metric_ball`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap07/section02.lean) | 保留教材声明 | — |
| `C-032c74e21638eb62f07c7793` | [`example_relation_membership`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap00/section03_part4.lean) | 保留教材声明 | — |
| `C-65ee6335fbab21b02c8c5f9f` | [`abs_basic_properties`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap01/section03.lean) | 保留教材声明 | — |
| `C-73eb58a8e9571ec88317f472` | [`limsup_liminf_properties`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap02/section03.lean) | 保留教材声明 | — |
| `C-05294e49ba4cf4e5ac7972c7` | [`lemma_3_3_1`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap03/section03.lean) | 保留教材声明 | — |
| `C-7597579f3d2f90c9f115e441` | [`iteratedDerivWithin_eq_iteratedDeriv_Icc`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap04/section03.lean) | 复用现有库 | [`ReasLib.Analysis.Calculus.IteratedDeriv.iteratedDerivWithin_eq_iteratedDeriv_Icc`](../../ReasLib/Analysis/Calculus/IteratedDeriv.lean) |
| `C-3e62bd127af6461a83a98b96` | [`darbouxIntegral_add`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap05/section02_part2.lean) | 保留教材声明 | — |
| `C-6f104aa7d4c3d92240afffef` | [`tendsto_subtype_coord_iff`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap06/section03.lean) | 保留教材声明 | — |
| `C-572a0e4f131fc7d8df90cbfc` | [`range_subset_closedBall_of_boundedSequence`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap07/section03.lean) | 保留教材声明 | — |
| `C-e003f09920880da4ba55e064` | [`sameCardinality_iff_cardinal_eq`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap00/section03_part5.lean) | 保留教材声明 | — |
| `C-d391db9bf7ab5b0f582b269d` | [`interval_real_iff_two_points_and_between`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap01/section04.lean) | 保留教材声明 | — |
| `C-959f91aab5c64eae4fd24c6d` | [`cauchySequence_iff_cauchySeq`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap02/section04.lean) | 保留教材声明 | — |
| `C-5957830a50f045f4d94bb76f` | [`book_uniformContinuous_iff_uniformContinuous`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap03/section04.lean) | 保留教材声明 | — |
| `C-69c2404bf3f68a5ec6421133` | [`inverse_derivative_at`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap04/section04.lean) | 保留教材声明 | — |
| `C-eafec38376c1fcecbb8ce963` | [`riemannIntegral_linearity`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap05/section02_part3.lean) | 保留教材声明 | — |
| `C-90ebc2f6d99c6bf788dd1d37` | [`pointwiseConverges_pow_even`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap06/section01.lean) | 保留教材声明 | — |
| `C-85d20ea5f281e2b1553ccc73` | [`metricCauchySequence_iff_cauchySeq`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap07/section04.lean) | 保留教材声明 | — |
| `C-3f9be80a1fc7e004e8f3c21d` | [`pow_two_le_factorial_succ`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap00/section03_part2.lean) | 保留教材声明 | — |
| `C-2cafe387d4ebcb7b0cc22544` | [`decimalPrefix_succ`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap01/section05.lean) | 保留教材声明 | — |
| `C-742ff573c4b270b19bdbd0c8` | [`partialSumsFromOne_eq_sum_range_succ`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap02/section05.lean) | 保留教材声明 | — |
| `C-8942adf8c4cfe87dc501eeed` | [`book_clusterPoint_atTop_iff_not_bddAbove`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap03/section05.lean) | 保留教材声明 | — |
| `C-6f145be706458227cff9109e` | [`hasDerivAt_sq`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap04/section01.lean) | 保留教材声明 | — |
| `C-f4dfe8778b0309ebbfd21eca` | [`continuousOn_riemannIntegrableOn`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap05/section02_part4.lean) | 保留教材声明 | [`continuousOn_riemannIntegrableOn`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap05/section02_part4.lean)<br>[`riemannIntegral_tendsto_of_nested_intervals`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap05/section02_part4.lean)<br>[`continuousOn_Icc_of_continuousAt`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap05/section02_part4.lean)<br>[`riemannIntegrableOn_of_continuousAt_Ioo`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap05/section02_part4.lean)<br>[`riemannIntegrableOn_of_finite_discontinuities`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap05/section02_part4.lean)<br>[`riemannIntegral_congr_on_Icc`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap05/section02_part4.lean) |
| `C-30f734c5efba385c6859d577` | [`tendsto_example6_2_1_fn_of_pos`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap06/section02.lean) | 保留教材声明 | — |
| `C-e0e8dd3ab1aa46a0c4b5ce5d` | [`metricContinuousAt_iff_continuousAt`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap07/section05.lean) | 保留教材声明 | — |
| `C-38ebc2466597d4a2ea5984bd` | [`mem_cartesianProductElementCollection`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap00/section03_part3.lean) | 保留教材声明 | — |
| `C-f7b6798b40369ea469a61ab0` | [`OrderedSet.supremum_spec`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap01/section01.lean) | 保留教材声明 | — |
| `C-b291fb062904b6586da3d91c` | [`limsup_nonneg_of_nonneg`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap02/section06.lean) | 提升到 ReasLib | [`limsup_nonneg_of_nonneg`](../../ReasLib/Analysis/Order/LiminfLimsup.lean) |
| `C-912bd131230e9062c6d8c0ef` | [`increasingOn_iff_monotoneOn_real`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap03/section06.lean) | 保留教材声明 | — |
| `C-2ab9e1814a7714a05758e3dd` | [`relativeMinOn_iff_isLocalMinOn`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap04/section02.lean) | 保留教材声明 | — |
| `C-e8965aa2a236e26833d8c019` | [`bounded_of_eq_off_finite`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap05/section02_part5.lean) | 保留教材声明 | — |
| `C-e472a45d44d635d5efee43ad` | [`sequentialContinuousAt_iff`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap06/section03.lean) | 保留教材声明 | — |
| `C-148bfb0b24dca5fbec3a4347` | [`fixedPoint_iff_isFixedPt`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap07/section06.lean) | 保留教材声明 | — |
| `C-0897997b8e22ad5f847ed072` | [`reflexiveRelationOn_iff`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap00/section03_part4.lean) | 保留教材声明 | — |
| `C-3d76a84166b3cb8adad749c5` | [`real_unique_complete_ordered_field`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap01/section02.lean) | 复用现有库 | `ConditionallyCompleteLinearOrderedField.inducedOrderRingIso` |
| `C-c6fa7918afaad5fd0c296f97` | [`range_subset_closedBall_iff_abs_bound`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap02/section01.lean) | 保留教材声明 | — |
| `C-a9853a170786acd1c2475ff4` | [`isClusterPoint_iff_exists_seq_tendsto`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap03/section01.lean) | 保留教材声明 | — |
| `C-c30f7f6b47e688e02b9a9a96` | [`taylorWithinEval_eq_taylorPolynomial`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap04/section03.lean) | 保留教材声明 | — |
| `C-6e4cfa539b5b7129ad7dc864` | [`upper_lower_gap_degenerate_interval`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap05/section02_part6.lean) | 保留教材声明 | — |
| `C-cf2f6d62525d67ffd6db4873` | [`tendsto_partialSums_geometric_of_abs_lt_one`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap06/section01.lean) | 保留教材声明 | `IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap06.section01.tendsto_partialSums_geometric_of_abs_lt_one` |
| `C-06d58964cf9ea14e3bd7ba49` | [`metricAxioms_iff_metricSpace`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap07/section01.lean) | 保留教材声明 | — |
| `C-bf798beddf0403a20b56e8c5` | [`finiteElementCollection_iff_setFinite`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap00/section03_part5.lean) | 保留教材声明 | — |
| `C-d64b6503d8da48f80a015dc4` | [`real_abs_add_le`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap01/section03.lean) | 保留教材声明 | — |
| `C-3ea191df861f934daf01c906` | [`squeeze_convergentSequence`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap02/section02.lean) | 保留教材声明 | — |
| `C-80434fd5c4854ce7bb5550ae` | [`continuousOnSet_iff`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap03/section02.lean) | 保留教材声明 | — |
| `C-83cfc34540d6292288843172` | [`inverse_contDiff_on`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap04/section04.lean) | 保留教材声明 | — |
| `C-bf69e023eeb506bdf2c0dda1` | [`intervalIntegral_deriv_eq_sub`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap05/section03.lean) | 保留教材声明 | `intervalIntegral_deriv_eq_sub` |
| `C-7975b6a7227941e6173c3a07` | [`tendsto_example6_2_1_fn_zero`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap06/section02.lean) | 保留教材声明 | — |
| `C-5b3e7281134ecd409227c0a4` | [`closedBall_eq_metric_closedBall`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap07/section02.lean) | 保留教材声明 | — |
| `C-b21f16bdae9ca1a128107ba9` | [`pow_two_pred_le_factorial`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap00/section03_part2.lean) | 保留教材声明 | — |
| `C-21dc5b99f2e3cf67e2641a09` | [`cantor_real_uncountable`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap01/section04.lean) | 保留教材声明 | — |
| `C-c61b3295cd7f75d5f42a94cb` | [`limsup_liminf_def_via_tail_extrema`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap02/section03.lean) | 保留教材声明 | — |
| `C-40093a08789f4968577d0c54` | [`theorem_3_3_2_min_helper`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap03/section03.lean) | 保留教材声明 | — |
| `C-f581e0c440618d6f6d583cf8` | [`hasDerivAt_affine`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap04/section01.lean) | 保留教材声明 | — |
| `C-d1294f4943a61fe72f43d2b0` | [`log_satisfies_LogAxioms`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap05/section04.lean) | 保留教材声明 | — |
| `C-829eff3fa1fbb64770ea2cca` | [`sequentialContinuous_iff`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap06/section03.lean) | 保留局部辅助声明、保留教材声明 | — |
| `C-8a6cbccb86a366de09bde34f` | [`metricBoundedSequence_of_isBounded_range`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap07/section03.lean) | 保留教材声明 | — |
| `C-dbf78399c552feb1168154e4` | [`functionGraphToSubtypeFun_mem`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap00/section03_part3.lean) | 保留教材声明 | — |
| `C-fae63bd792860c79f76b39a9` | [`decimalPrefix_nonneg`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap01/section05.lean) | 保留教材声明 | — |
| `C-59dc3dc33dc2f04714701bef` | [`example_242_one_div_nat_cauchy`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap02/section04.lean) | 保留教材声明 | — |
| `C-d2715a8b7759458ae73414b9` | [`abs_sq_sub_sq_le_two_abs_sub`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap03/section04.lean) | 保留教材声明 | — |
| `C-01e897b74cb83945ddee2888` | [`deriv_eq_zero_of_relative_extremum`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap04/section02.lean) | 保留教材声明 | — |
| `C-1fa29c9b1efc5ec762452fcc` | [`integrableOn_Icc_one_div_rpow`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap05/section05.lean) | 保留教材声明 | — |
| `C-0174ccff5331faa20799e127` | [`tendsto_sin_nat_mul_zero`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap06/section01.lean) | 保留教材声明 | — |
| `C-0ca53f9c6e562b727db254c9` | [`metricCauchySequence_of_tendsto`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap07/section04.lean) | 保留教材声明 | — |
| `C-0d13e5cb8d8006b75c4745bf` | [`symmetricRelationOn_iff`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap00/section03_part4.lean) | 保留教材声明 | — |
| `C-87dddf0c3a1e96440ea9c082` | [`OrderedSet.infimum_spec`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap01/section01.lean) | 保留教材声明 | — |
| `C-2fb74acc996bde35a58bb821` | [`seriesConvergesTo_iff_hasSum_shift`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap02/section05.lean) | 保留教材声明 | `seriesConvergesTo_iff_hasSum_shift` |
| `C-bd8da15295b501a5f35e1168` | [`book_clusterPoint_atBot_iff_not_bddBelow`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap03/section05.lean) | 保留教材声明 | — |
| `C-2306aae5c24f418374ba5086` | [`taylor_with_remainder_pos`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap04/section03.lean) | 保留局部辅助声明、保留教材声明、复用现有库 | [`iteratedDerivWithin_eq_iteratedDeriv_Icc`](../../ReasLib/Analysis/Calculus/IteratedDeriv.lean) |
| `C-3345c2bc113108e5e63a0392` | [`dirichletFunction_bounds`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap05/section01.lean) | 保留教材声明 | — |
| `C-5b1a372871adcf0fa9c8c245` | [`example6_2_1_limit_not_continuous`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap06/section02.lean) | 保留局部辅助声明、保留教材声明 | — |
| `C-8aed085cd42b6a3af7b3c1f6` | [`continuousAt_iff_tendsto_seq`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap07/section05.lean) | 复用现有库 | `tendsto_nhds_iff_seq_tendsto` |
| `C-7760a69ff580d1baa6cc39ed` | [`infiniteElementCollection_iff_setInfinite`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap00/section03_part5.lean) | 保留教材声明 | — |
| `C-3a372b212be7e90807389edd` | [`real_le_zero_of_le_pos`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap01/section02.lean) | 保留教材声明 | — |
| `C-3383a9f84bd755f3d87a034a` | [`rpow_inv_natCast_le_pow`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap02/section06.lean) | 保留教材声明 | — |
| `C-b9abb516fdde081f24d0899a` | [`strictlyIncreasingOn_iff_strictMonoOn_real`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap03/section06.lean) | 保留教材声明 | — |
| `C-73659eb65bd508eb040f2d22` | [`exists_Ioo_subset_of_mem`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap04/section04.lean) | 保留教材声明 | — |
| `C-ce29be7cba4600d3553a4504` | [`intervalPartition_refine_with_point`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap05/section02_part1.lean) | 保留教材声明 | — |
| `C-a974ed56ec6b59f43ae91570` | [`picard_existence_uniqueness`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap06/section03.lean) | 保留教材声明 | — |
| `C-c2ca192e3a6398a23dacf2bf` | [`contraction_unique_fixedPoint`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap07/section06.lean) | 保留教材声明 | — |
| `C-ae39536e6004927932b19d61` | [`rewrite_neg_ratio`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap00/section03_part2.lean) | 保留局部辅助声明、保留教材声明 | — |
| `C-fa19039d7e478477e9ed5cae` | [`real_abs_abs_sub_abs_le`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap01/section03.lean) | 复用现有库 | `abs_abs_sub_abs_le_abs_sub` |
| `C-c860b82b03c80a422ca6a6cb` | [`boundedSequence_iff_isBounded_range`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap02/section01.lean) | 保留教材声明 | — |
| `C-7eabbe8a4fbb2f2838b993aa` | [`exists_mem_near_cluster`](../../Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025/Chap03/section01.lean) | 保留教材声明 | — |
