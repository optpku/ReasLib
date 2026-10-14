# Beck · 一阶优化方法

[返回仓库首页](../../README.md#教材目录) · [三书实验报告](../three-book-experiment/report.md)

[整合后的教材源码](../../Books/FirstOrderMethodsOptimization_Beck_2017) · [固定上游来源](https://github.com/optpku/ReasBook/tree/f9674e6420188b5921fdbff7917aaf0e10cfa8a0/ReasBook/Books/FirstOrderMethodsOptimization_Beck_2017)

本批次选取 **100 项，100 项通过**；Lean 4.30.0。表格来自最终验收记录，不代表整本教材的完整覆盖率。

已记录 token：**434,821,477**；已知估算费用：**$46.33**。费用存在历史缺口，详见[统一计费口径](../three-book-experiment/report.md#用量与计费口径)。

验收提交：[`f123035`](https://github.com/wl-ma/ReasLib/commit/f123035ea71ea5ff48f1706cb0b69831fa8078cd)。源码链接浏览当前仓库版本；历史验收状态以固定提交和审计记录为准。

## 整合结果

保留教材声明 83 项、复用现有库 7 项、保留局部辅助声明 18 项、提升到 ReasLib 6 项、移除冗余 3 项。每项可包含多种决策，数量不能直接相加。

## 条目与来源

点击原声明查看教材文件；最终名称旁有文件链接时，表示记录了明确的归属文件。未记录归属文件的名称保持文本形式，不推断其位置。完整陈述、校验值及用量见 [items.json](../three-book-experiment/items.json)。

| 条目编号 | 原声明与教材源码 | 处理方式 | 最终声明与归属 |
|---|---|---|---|
| `C-8b81571ebe6755301c833219` | [`mem_halfSpace_iff`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap01/Definition_1_13.lean) | 保留教材声明、复用现有库 | [`halfSpace`](../../ReasLib/Analysis/InnerProductSpace/Halfspace.lean)<br>[`mem_halfSpace_iff`](../../ReasLib/Analysis/InnerProductSpace/Halfspace.lean) |
| `C-ec004c58590fc5cbaf020630` | [`continuous_real_isClosed`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap02/Corollary_2_1.lean) | 保留教材声明 | — |
| `C-5400bdcd657b172cc583be45` | [`convex_function_exists_pos_lipschitzOnWith_toReal_of_isCompact_subset_interior`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap03/Corollary_3_29.lean) | 保留教材声明 | `convex_function_toReal_lipschitzOnWith_of_isCompact` |
| `C-7165d2f278d3f72e64c1fbe5` | [`conjugate_function_apply`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap04/Definition_4_1.lean) | 复用现有库 | [`conjugate_function_apply`](../../ReasLib/Analysis/Convex/Conjugate.lean) |
| `C-009c4cdfacec62e8fd90989e` | [`conjugateFunctionStrongDual_closedConvex`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap05/ConjugateFunctionStrongDual.lean) | 保留教材声明 | — |
| `C-e6d58e35e0194c45586bdf03` | [`mem_hyperplane_ones_iff_sum_eq_one`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap06/Corollary_6_29.lean) | 保留局部辅助声明 | — |
| `C-fe2022b78860592e69973fa1` | [`symmetric_eigenvalue_function_antitone`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap07/Definition_7_10.lean) | 保留教材声明 | — |
| `C-a55f84c6ee34863006700d96` | [`gradient_method_zero`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap08/Algorithm_8_1.lean) | 保留教材声明 | — |
| `C-11c3ce96fc4357148a9de383` | [`bregmanDistance_eq_zero_of_eq`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap09/Definition_9_2.lean) | 保留局部辅助声明、保留教材声明 | — |
| `C-195ac3c1106a65f610d5aaaf` | [`is_proximal_gradient_trajectory_step`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap10/Algorithm_10_1.lean) | 保留教材声明 | — |
| `C-068d33b2790631d0db0e4a4d` | [`stochastic_projected_subgradient_method_one_step_eq`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap11/Algorithm_11_1.lean) | 保留教材声明 | — |
| `C-cac2c5d6d5b21af208698c16` | [`dual_based_proximal_gradient_dual_lipschitz_constant_eq`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap12/Algorithm_12_1.lean) | 保留教材声明 | — |
| `C-aad1689f8daa25659488b309` | [`mem_generalized_conditional_gradient_argmin_extendedIndicator_iff`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap13/Algorithm_13_1.lean) | 保留教材声明 | — |
| `C-02bfef67963489ea4ec48a04` | [`is_alternating_minimization_trajectory_step`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap14/Algorithm_14_1.lean) | 保留教材声明 | — |
| `C-552b46342c14f3c4486fc8fb` | [`admm_dual_update_objective_apply_eq_source_formula`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap15/Algorithm_15_1.lean) | 保留教材声明 | — |
| `C-b7475d8a4a7554d725ed57d8` | [`euclideanSpace_inner_eq_sum_mul`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap01/Definition_1_16.lean) | 保留教材声明 | — |
| `C-2ef6a996f14e0ce4ab517373` | [`support_function_finset_eq_sup'`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap02/Definition_2_10.lean) | 保留教材声明 | — |
| `C-154aa03126928b7570a498b4` | [`isMinOn_iff_exists_subgradient_nonneg_on_convex_set`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap03/Corollary_3_32.lean) | 保留教材声明 | — |
| `C-7c18ea40767e530081b4accd` | [`biconjugate_function_apply`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap04/Definition_4_2.lean) | 保留教材声明 | — |
| `C-ffd4b0b485892a3244ff5d8f` | [`hessian_matrix_isHermitian`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap05/Corollary_5_13.lean) | 保留教材声明 | — |
| `C-a018e89e2b09ecb9e84383a3` | [`isMinOn_univ_iff_prox_eq_singleton_self`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap06/Corollary_6_40.lean) | 保留教材声明 | — |
| `C-48b83881a37de9e68de48ae1` | [`symmetricSubtype_isHermitian`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap07/Definition_7_11.lean) | 保留教材声明 | — |
| `C-f17510218aac34388d065bc0` | [`stochastic_projected_subgradient_method_zero`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap08/Algorithm_8_10.lean) | 保留教材声明 | — |
| `C-d022f0d879b2da3b2d7cc824` | [`is_mirror_descent_trajectory_step`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap09/Definition_9_3.lean) | 保留教材声明 | — |
| `C-0e47ae229d89d3ba9fceaf80` | [`is_mfista_trajectory.y_zero`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap10/Algorithm_10_11.lean) | 保留教材声明 | [`is_mfista_trajectory`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap10/Algorithm_10_11.lean)<br>[`is_mfista_trajectory.instCoeFun`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap10/Algorithm_10_11.lean)<br>[`is_mfista_trajectory.y_zero`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap10/Algorithm_10_11.lean)<br>[`is_mfista_trajectory.z_eq`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap10/Algorithm_10_11.lean)<br>[`is_mfista_trajectory.x_next_objective_le_min`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap10/Algorithm_10_11.lean)<br>[`is_mfista_trajectory.y_succ`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap10/Algorithm_10_11.lean)<br>[`is_mfista_trajectory_iff`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap10/Algorithm_10_11.lean)<br>[`is_mfista_trajectory_x_next_objective_le_prox`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap10/Algorithm_10_11.lean)<br>[`is_mfista_trajectory_x_next_objective_le_current`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap10/Algorithm_10_11.lean)<br>[`IsFastProximalGradientProblem.IsMfistaTrajectory`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap10/Algorithm_10_11.lean) |
| `C-f71c5a66dbd8fafc2b5527c0` | [`block_proximal_gradient_update_eq_add_block_embedding`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap11/Algorithm_11_3.lean) | 保留教材声明 | `block_proximal_gradient_update_eq_add_block_embedding`<br>`block_proximal_gradient_update_apply_eq`<br>`block_proximal_gradient_update_apply_ne`<br>`block_proximal_gradient_update_eq_update` |
| `C-0540caa39fb627efd548a306` | [`one_dimensional_total_variation_dpg_x_eq`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap12/Algorithm_12_10.lean) | 保留教材声明 | — |
| `C-ff285e14387e79253dfba646` | [`is_generalized_conditional_gradient_trajectory_zero`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap13/Algorithm_13_2.lean) | 保留教材声明 | `is_generalized_conditional_gradient_trajectory`<br>`is_generalized_conditional_gradient_trajectory_zero`<br>`is_generalized_conditional_gradient_trajectory_argmin`<br>`is_generalized_conditional_gradient_trajectory_step` |
| `C-5adb1fbac847670e87f2b6c7` | [`is_alternating_minimization_alternative_trajectory_zero`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap14/Algorithm_14_2.lean) | 保留局部辅助声明、保留教材声明 | — |
| `C-04cda3bbdab747a797a293d2` | [`ad_lpmm_alpha_pos`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap15/Algorithm_15_10.lean) | 保留教材声明 | — |
| `C-38cf609ed0e1b371a6a03d89` | [`inner_eq_dotProduct_mulVec_of_posDef`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap01/Definition_1_17.lean) | 保留教材声明、复用现有库 | [`Matrix.inner_eq_dotProduct_mulVec_of_posDef`](../../ReasLib/Analysis/Matrix/PosDef.lean) |
| `C-2a2d0bf4b380dc632b033711` | [`isCone_iff_smul_mem`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap02/Definition_2_11.lean) | 提升到 ReasLib、移除冗余 | [`IsCone`](../../ReasLib/Analysis/Convex/Cone.lean)<br>[`isCone_iff_smul_mem`](../../ReasLib/Analysis/Convex/Cone.lean) |
| `C-84a57bc04d1c4de37db8c303` | [`isMinOn_stdSimplex_iff_exists_subgradient_vector_and_multiplier`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap03/Corollary_3_33.lean) | 保留教材声明 | `isMinOn_stdSimplex_iff_exists_subgradient_vector_and_multiplier` |
| `C-61940c8cd1a26f175bc0183b` | [`quadraticAffineObjective_rewrite`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap04/Definition_4_4.lean) | 复用现有库 | [`quadraticAffineObjective_rewrite`](../../ReasLib/Analysis/Matrix/QuadraticAffine.lean) |
| `C-200991b3be308864a5f7422f` | [`is_l_smooth_on_iff`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap05/Definition_5_1.lean) | 保留教材声明 | — |
| `C-2a0790eb2db5e775c41ef5cf` | [`moreau_quadratic_kernel_ne_bot`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap06/Corollary_6_56.lean) | 保留教材声明 | — |
| `C-44d4ebfd22073c3c1e6a5575` | [`mem_spectahedron_iff`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap07/Definition_7_12.lean) | 提升到 ReasLib | [`spectahedron`](../../ReasLib/Analysis/Matrix/Spectahedron.lean)<br>[`mem_spectahedron_iff`](../../ReasLib/Analysis/Matrix/Spectahedron.lean) |
| `C-c78ec8315cf96ea659a11695` | [`finite_sum_projected_subgradient_method_succ`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap08/Algorithm_8_11.lean) | 保留局部辅助声明、保留教材声明 | — |
| `C-484a5fcd4764c15a8a9d2b4a` | [`is_mirror_c_trajectory_step`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap09/Definition_9_6.lean) | 保留教材声明 | — |
| `C-5b1b00749fe53df8f7a2871b` | [`add_one_half_le_fista_momentum_update`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap10/Algorithm_10_13.lean) | 保留教材声明 | — |
| `C-dba6973ac3f62baa9108b502` | [`cyclic_block_proximal_gradient_prefix_fold_eq_inner_iterate`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap11/Algorithm_11_4.lean) | 保留教材声明 | — |
| `C-870d7c6a3f65b5a696fa5ed9` | [`one_dimensional_total_variation_fdpg_u_eq`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap12/Algorithm_12_11.lean) | 保留教材声明 | — |
| `C-3a11f09948b7ec55fd7e3043` | [`polytope_quadratic_vertex_mem_feasible_set`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap13/Algorithm_13_5.lean) | 保留教材声明 | `polytope_quadratic_ratio_clip_mem_exact_line_search_stepsizes`<br>`polytope_quadratic_exact_line_search_ratio_nonneg`<br>`polytope_quadratic_conditional_gradient_stop_one_step` |
| `C-7170302816b2dba46e212b5f` | [`two_block_alternating_minimization_step`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap14/Algorithm_14_8.lean) | 保留局部辅助声明、保留教材声明 | — |
| `C-7fb44fb08773092a59b7eca2` | [`IsADMMSoftThresholdTrajectoryV1.toIsADMMAlternatingTrajectory`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap15/Algorithm_15_11.lean) | 保留教材声明 | — |
| `C-7b65de81e21f8ec852f11cdb` | [`euclideanSpace_norm_eq_sqrt_sum_sq`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap01/Definition_1_18.lean) | 保留教材声明 | `qNorm_sq_eq_dotProduct_mulVec_self` |
| `C-5c27c3ad3934a0af80b67cd6` | [`polar_cone_eq_neg_dual`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap02/Definition_2_12.lean) | 保留教材声明 | — |
| `C-47832023cd2cb2255864b6a0` | [`is_subgradient_at_iff_forall_mem_effective_domain`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap03/Definition_3_1.lean) | 保留教材声明 | — |
| `C-af4edd6c1a9cb1c6188678fd` | [`fenchel_split_lagrangian_eq_neg_conjugate_integrands`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap04/Definition_4_8.lean) | 保留教材声明 | — |
| `C-85a40b9e9b585da0590786b1` | [`weightedValue_eq_coe_toRealCombo`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap05/Definition_5_16.lean) | 保留局部辅助声明、保留教材声明 | — |
| `C-ac8cd975c9633239435afa64` | [`scaled_scaled_function_eq_sum_scale`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap06/Corollary_6_64.lean) | 保留局部辅助声明 | — |
| `C-7bb22b9cf5c7c51ad64f6da9` | [`symmetric_schatten_one_norm_nonneg`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap07/Definition_7_13.lean) | 保留教材声明 | — |
| `C-1a0f1894c373c5348ae28264` | [`set_nonempty_of_mem`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap08/Algorithm_8_12.lean) | 复用现有库 | `Set.nonempty_of_mem` |
| `C-e183b8be6fba015e71bb7f21` | [`mirrorDescentLinearIndicatorData`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap09/Lemma_9_13.lean) | 保留教材声明 | — |
| `C-f1ab238f6ec392926cef0c64` | [`vfista_x_succ`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap10/Algorithm_10_14.lean) | 保留局部辅助声明、保留教材声明 | — |
| `C-fcae37b3bfae49216beddf08` | [`randomized_block_proximal_gradient_method_succ`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap11/Algorithm_11_5.lean) | 保留教材声明 | — |
| `C-b2a9699257507c2efe49448c` | [`two_dimensional_tv_l1_fdpg_state_succ`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap12/Algorithm_12_12.lean) | 保留局部辅助声明 | — |
| `C-ce70d5e0448052a68bb11e63` | [`algorithm_13_6_initialization.toIsStrictVertexSublevelInitialPoint`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap13/Algorithm_13_6.lean) | 保留教材声明、移除冗余 | [`algorithm_13_6_step4_output`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap13/Algorithm_13_6.lean)<br>[`algorithm_13_6_initialization`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap13/Algorithm_13_6.lean)<br>[`algorithm_13_6_initialization.toIsStrictVertexSublevelInitialPoint`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap13/Algorithm_13_6.lean)<br>[`algorithm_13_6_initialization.objective_lt_vertex`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap13/Algorithm_13_6.lean)<br>[`algorithm_13_6_initialization.eq_weighted_sum`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap13/Algorithm_13_6.lean)<br>[`algorithm_13_6_initialization.weight_pos`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap13/Algorithm_13_6.lean)<br>[`algorithm_13_6_initialization.mem_feasible_set`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap13/Algorithm_13_6.lean) |
| `C-51018425d1cab040358a2a98` | [`joint_convex_split_objective_is_convex_function`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap14/Algorithm_14_8/PairBridge.lean) | 保留教材声明 | — |
| `C-cf7f03b9e7bb86cb37a8bf81` | [`admmLinearCompositeV2_xResolvent_isInvertible`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap15/Algorithm_15_12.lean) | 保留教材声明 | — |
| `C-2932e160c614d122a1783ecb` | [`norm_toLp_eq_sum_abs_rpow`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap01/Definition_1_19.lean) | 提升到 ReasLib | [`WithLp.norm_toLp_eq_sum_abs_rpow`](../../ReasLib/Analysis/Normed/Lp/PiLp.lean) |
| `C-be06927138e08cfedf03547e` | [`extendedIndicator_eq_indicator_compl`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap02/Definition_2_2.lean) | 保留教材声明 | — |
| `C-c28da4b96cd75b0cc1ce8af4` | [`finite_domain_eq_effective_domain`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap03/Definition_3_10.lean) | 保留教材声明 | `finite_domain`<br>`mem_finite_domain`<br>`finite_domain_eq_effective_domain`<br>`is_differentiable_at`<br>`is_differentiable_at_iff_exists_hasFDerivAt` |
| `C-76a803f66e16d890a48dd333` | [`biconjugate_function_apply_le`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap04/Lemma_4_1.lean) | 保留教材声明 | — |
| `C-fb69cc7db8fe82b337003363` | [`effective_domain_add_eq_inter`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap05/Lemma_5_20.lean) | 保留局部辅助声明、保留教材声明 | — |
| `C-8060b2f8e4ca6b1a0e03163b` | [`mem_proximal_mapping_iff`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap06/Definition_6_1.lean) | 保留教材声明 | — |
| `C-d4377737b45c4bfd539d5379` | [`isSymmetricSpectralSet_iff_exists_associatedSet`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap07/Definition_7_14.lean) | 保留局部辅助声明、保留教材声明 | — |
| `C-97577c8475d5c9111233ff5f` | [`incremental_projected_subgradient_inner_iterate_zero`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap08/Algorithm_8_13.lean) | 保留教材声明 | — |
| `C-9971f26ff00560a4c13604c6` | [`positiveStepsizePrefixSum_pos`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap09/Lemma_9_14.lean) | 保留局部辅助声明 | — |
| `C-d5fdf192c91636017701b7ce` | [`proximal_gradient_backtracking_trial_stepsize_pos`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap10/Algorithm_10_2.lean) | 保留教材声明 | — |
| `C-cabdbb1f71a1bfd640ddb416` | [`RandomizedBlockProximalGradientAssumptions.ofIsBlockProximalGradientProblem`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap11/Definition_11_13.lean) | 保留教材声明、移除冗余 | — |
| `C-5d1fc6c46755fa6f3798eec1` | [`dual_block_proximal_gradient_stepsize_parameter_lower_bound`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap12/Algorithm_12_13.lean) | 保留教材声明 | — |
| `C-e7a98c75a30bebda11e02e95` | [`is_randomized_generalized_block_conditional_gradient_trajectory_zero`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap13/Algorithm_13_7.lean) | 保留教材声明 | — |
| `C-f0cfc8597cd8e16e13e33d29` | [`IsAlternatingMinimizationCompositeModel.f_effective_domain_nonempty`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap14/AlternatingMinimizationCompositeModel.lean) | 保留教材声明 | — |
| `C-4cd6d964fcb83554fe668e63` | [`ad_lpmm_l1_residual_alpha_pos`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap15/Algorithm_15_13.lean) | 保留教材声明 | `ad_lpmm_l1_residual_alpha_pos` |
| `C-6a0bfc28e101d5eb9057a61f` | [`mem_nonnegativeOrthant_iff`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap01/Definition_1_21.lean) | 提升到 ReasLib | [`mem_nonnegativeOrthant_iff`](../../ReasLib/Analysis/Order/NonnegativeOrthant.lean) |
| `C-ea46b1d87f2dae25fef2608d` | [`continuousOn_effective_domain_iff_subtype_seq_tendsto`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap02/Definition_2_4.lean) | 保留教材声明 | — |
| `C-f0b7b23c3374396a7c987a27` | [`affine_constrained_dual_problem_value_eq_sSup_image_effective_domain`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap03/Definition_3_11.lean) | 保留教材声明 | — |
| `C-03872eea14a9b47304fea5ef` | [`conjugate_function_extendedIndicator_eq_support_function`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap04/Proposition_4_1.lean) | 保留教材声明 | — |
| `C-106abfdd4cb9be4a77ce178a` | [`real_slope_mem_euclideanSubdifferential_iff`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap05/Lemma_5_22.lean) | 保留教材声明 | `FirstOrderMethodsOptimization_Beck_2017.Chap05.Lemma_5_22.real_slope_mem_euclideanSubdifferential_iff` |
| `C-207805f9f46b8c9bcbd84c2b` | [`scaled_function_proper_of_pos`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap06/Definition_6_10.lean) | 保留教材声明 | — |
| `C-beb102a411b8e50655f7520e` | [`singular_value_function_antitone`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap07/Definition_7_15.lean) | 保留教材声明 | — |
| `C-6976eaa319b4f454e106cb2a` | [`dual_projected_subgradient_method_succ_of_constraint_vector_eq_zero`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap08/Algorithm_8_14.lean) | 保留教材声明 | — |
| `C-57500d012459dc711f5afa36` | [`fixed_iteration_uniform_steps_eq_const`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap09/Lemma_9_15.lean) | 保留局部辅助声明、保留教材声明 | — |
| `C-71b0df3ab403848f0242da33` | [`proximal_gradient_backtracking_B2_accepts_iff`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap10/Algorithm_10_3.lean) | 保留教材声明 | — |
| `C-b8d544388651b6941c8f50f1` | [`randomizedBlockHistoryIndepCurrent`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap11/Definition_11_14.lean) | 保留局部辅助声明 | — |
| `C-ef0a3f0d072803e8778d28f1` | [`mem_dual_primal_x_argmax_duplication_iff`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap12/Algorithm_12_13/Comparison.lean) | 保留教材声明 | — |
| `C-ff80dea50ce4a6ea9dec0c1c` | [`generalized_conditional_gradient_optimal_value_eq_sInf`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap13/Assumption_13_1.lean) | 保留教材声明 | `generalized_conditional_gradient_optimal_value`<br>`generalized_conditional_gradient_optimal_value_eq_sInf` |
| `C-229f800acb0be94b8cbb95a0` | [`ereal_coe_finset_sum_aux`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap14/CompositeObjectiveDomain.lean) | 保留局部辅助声明 | — |
| `C-e4e67259f87a6a98dca3444d` | [`ad_lpmm_basis_pursuit_x_zero`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap15/Algorithm_15_14.lean) | 保留教材声明 | — |
| `C-3e881eb8a841940d03146b96` | [`mem_positiveOrthant_iff`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap01/Definition_1_22.lean) | 复用现有库 | [`positiveOrthant`](../../ReasLib/Analysis/Order/PositiveOrthant.lean)<br>[`mem_positiveOrthant_iff`](../../ReasLib/Analysis/Order/PositiveOrthant.lean) |
| `C-7879e6fa71d34ac55b56a885` | [`IsCoerciveExtendedRealFunction.tendsto_top_cocompact`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap02/Definition_2_5.lean) | 保留局部辅助声明、保留教材声明 | — |
| `C-01b8dec58fd3ffa36a7d4155` | [`median_set_eq_inter_of_nonempty`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap03/Definition_3_13.lean) | 保留局部辅助声明、提升到 ReasLib | [`median_set_eq_inter_of_nonempty`](../../ReasLib/Order/Median.lean)<br>[`median_set`](../../ReasLib/Order/Median.lean)<br>[`median_set_empty`](../../ReasLib/Order/Median.lean)<br>[`mem_median_set_iff_of_nonempty`](../../ReasLib/Order/Median.lean)<br>[`mem_median_set_iff`](../../ReasLib/Order/Median.lean)<br>[`median_set_eq_singleton_of_strictMono_odd`](../../ReasLib/Order/Median.lean)<br>[`median_set_eq_Icc_of_strictMono_even`](../../ReasLib/Order/Median.lean) |
| `C-f462d3723a74ea48c6643b05` | [`powerAbsoluteObjective_le_conjugateValue`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap04/Proposition_4_10.lean) | 保留教材声明 | `powerAbsoluteObjective_le_conjugateValue` |
| `C-b3ec8c4f64b2e98c69a0cde1` | [`Convex.combo_intrinsicInterior_closure_mem_intrinsicInterior`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap05/Lemma_5_23.lean) | 复用现有库 | [`Convex.combo_intrinsicInterior_closure_mem_intrinsicInterior`](../../ReasLib/Analysis/Convex/IntrinsicInterior.lean) |
| `C-8cbc21ce66c08da8c39bcc67` | [`quadratic_over_linear_of_pos`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap06/Definition_6_11.lean) | 保留教材声明 | — |
| `C-85947619d25446da3217a6a7` | [`Matrix.isGeneralizedDiag_iff_isDiag`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap07/Definition_7_17.lean) | 提升到 ReasLib | [`Matrix.IsGeneralizedDiag`](../../ReasLib/Analysis/Matrix/Diag.lean)<br>[`Matrix.isGeneralizedDiag_iff_isDiag`](../../ReasLib/Analysis/Matrix/Diag.lean) |
| `C-9301113ea5f69b2d6a51a05d` | [`dual_projected_subgradient_lp_method_succ`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap08/Algorithm_8_15.lean) | 保留教材声明 | — |
| `C-a90c48de0e154f6cd82a4e06` | [`mirrorCOptimalPoint_memEffectiveDomain`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap09/Lemma_9_25.lean) | 保留局部辅助声明、保留教材声明 | — |
| `C-5ab3cd483d459b581c4190e2` | [`constrained_s_fista_succ`](../../Books/FirstOrderMethodsOptimization_Beck_2017/Chap10/Algorithm_10_59.lean) | 保留教材声明 | — |
