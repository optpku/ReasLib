# Optlib 来源合并清单

815项全部已合并：695条原结论、120项辅助声明；固定源提交 `5da27c5f95aa`。每项原陈述、处理决定、恢复及核验证据保留在[完整账本](docs/merge-list.json)。

本表列出当前数学接口或组合资源，不要求每个来源新增一个公共名字；私有证明与定义处置详见[当前来源映射](../../docs/integration/optlib/source-map.json)。全局状态见[CURRENT_STATUS](CURRENT_STATUS.md)，归并统计见[MERGE_STATISTICS](MERGE_STATISTICS.md)。

## Optlib/Algorithm/ADMM/Inv_bounded.lean

| ID | 原声明 | 类型 | 当前数学接口 / 组合资源 |
| --- | --- | --- | --- |
| OPTLIB-0001 | [KerA_bot](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Inv_bounded.lean#L17) | lemma | `LinearMap.ker_eq_bot` |
| OPTLIB-0002 | [KerA_eq_KerA'A](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Inv_bounded.lean#L21) | lemma | `ContinuousLinearMap.ker_adjoint_comp_self` |
| OPTLIB-0003 | [KerA'A_bot](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Inv_bounded.lean#L31) | lemma | `ContinuousLinearMap.adjoint_comp_self_injective_iff`<br>`LinearMap.ker_eq_bot` |
| OPTLIB-0004 | [A'A_inj](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Inv_bounded.lean#L36) | lemma | `ContinuousLinearMap.adjoint_comp_self_injective_iff` |
| OPTLIB-0005 | [A'A_Sur](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Inv_bounded.lean#L39) | lemma | `ContinuousLinearMap.adjoint_comp_self_injective_iff`<br>`LinearMap.surjective_of_injective` |
| OPTLIB-0006 | [inv_bounded₁](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Inv_bounded.lean#L44) | lemma | `LinearMap.injective_iff_antilipschitz`<br>`ContinuousLinearMap.bound_of_antilipschitz` |
| OPTLIB-0007 | [inv_bounded₂'](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Inv_bounded.lean#L54) | lemma | `ContinuousLinearMap.bound` |
| OPTLIB-0008 | [inv_bounded₂](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Inv_bounded.lean#L64) | lemma | `LinearMap.injective_iff_antilipschitz`<br>`ContinuousLinearMap.bound_of_antilipschitz` |
## Optlib/Algorithm/ADMM/Lemma.lean

| ID | 原声明 | 类型 | 当前数学接口 / 组合资源 |
| --- | --- | --- | --- |
| OPTLIB-0009 | [Existance_of_kkt](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L25) | structure | `OptlibRecovery.ADMMScheme.Existance_of_kkt` |
| OPTLIB-0010 | [Setting](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L37) | class | `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.Setting` |
| OPTLIB-0011 | [Satisfaction_ofthekkt](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L65) | lemma | `ADMM.Proof.Satisfaction_ofthekkt（正式私有证明）` |
| OPTLIB-0012 | [e₁](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L69) | def | `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.e₁` |
| OPTLIB-0013 | [e₂](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L71) | def | `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.e₂` |
| OPTLIB-0014 | [ey](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L73) | def | `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.ey` |
| OPTLIB-0015 | [u](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L77) | def | `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.u` |
| OPTLIB-0016 | [v](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L80) | def | `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.v` |
| OPTLIB-0017 | [Ψ](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L83) | def | `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.Ψ` |
| OPTLIB-0018 | [Φ](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L85) | def | `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.Φ` |
| OPTLIB-0019 | [υ](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L87) | def | `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.υ` |
| OPTLIB-0020 | [M](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L90) | def | `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.M` |
| OPTLIB-0021 | [f₁_continuous](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L93) | lemma | `ADMM.Proof.f₁_continuous（正式私有证明）` |
| OPTLIB-0022 | [f₂_continuous](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L96) | lemma | `ADMM.Proof.f₂_continuous（正式私有证明）` |
| OPTLIB-0023 | [inner_convex1](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L99) | lemma | `LinearMap.convexOn`<br>`ConvexOn.comp_affineMap` |
| OPTLIB-0024 | [inner_convex2](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L133) | lemma | `LinearMap.convexOn`<br>`ConvexOn.comp_affineMap` |
| OPTLIB-0025 | [norm_covex1](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L168) | lemma | `half_norm_sq_convexOn_univ`<br>`ConvexOn.comp_affineMap`<br>`ConvexOn.smul` |
| OPTLIB-0026 | [norm_covex2](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L201) | lemma | `half_norm_sq_convexOn_univ`<br>`ConvexOn.comp_affineMap`<br>`ConvexOn.smul` |
| OPTLIB-0027 | [ADMM_iter_process₁'_eq3_1'](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L236) | lemma | `hasGradientAt_const` |
| OPTLIB-0028 | [ADMM_iter_process₁'_eq3_1](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L241) | lemma | `subdifferentialWithinAt_eq_singleton`<br>`hasGradientAt_const` |
| OPTLIB-0029 | [inner_gradient](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L248) | lemma | `ContinuousLinearMap.hasFDerivAt`<br>`ContinuousLinearMap.adjoint_inner_left`<br>`hasGradientAt_iff_hasFDerivAt` |
| OPTLIB-0030 | [ADMM_iter_process₁'_eq3_2'_1](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L264) | lemma | `ContinuousLinearMap.hasFDerivAt`<br>`ContinuousLinearMap.adjoint_inner_left`<br>`hasGradientAt_iff_hasFDerivAt` |
| OPTLIB-0031 | [ADMM_iter_process₁'_eq3_2'](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L269) | lemma | `ContinuousLinearMap.hasFDerivAt`<br>`ContinuousLinearMap.adjoint_inner_left`<br>`HasGradientAt.add_const` |
| OPTLIB-0032 | [inner_continuous1](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L288) | lemma | `ContinuousLinearMap.continuous`<br>`Continuous.inner`<br>`Continuous.add`<br>`Continuous.sub` |
| OPTLIB-0033 | [ADMM_iter_process₁'_eq3_2](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L297) | lemma | `subdifferentialWithinAt_eq_singleton` |
| OPTLIB-0034 | [norm_comm](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L303) | lemma | `ADMM.norm_comm（正式私有证明）` |
| OPTLIB-0035 | [Gradient_of_quadratic_forms](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L312) | lemma | `ContinuousLinearMap.hasGradientAt_const_mul_norm_sub_sq` |
| OPTLIB-0036 | [ADMM_iter_process₁'_eq3_3'](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L373) | lemma | `ContinuousLinearMap.hasGradientAt_const_mul_norm_sub_sq` |
| OPTLIB-0037 | [ADMM_iter_process₁'_eq3_3](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L413) | lemma | `subdifferentialWithinAt_eq_singleton`<br>`ContinuousLinearMap.hasGradientAt_const_mul_norm_sub_sq` |
| OPTLIB-0038 | [ADMM_iter_process₁'_eq2_1'](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L419) | lemma | `augmentedLagrangian` |
| OPTLIB-0039 | [ADMM_iter_process₁'_eq2_1'_1](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L426) | lemma | `Eq.refl` |
| OPTLIB-0040 | [ADMM_iter_process₁'_eq2_1](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L441) | lemma | `subdifferentialAt_add_eq_of_continuousAt` |
| OPTLIB-0041 | [ADMM_iter_process₁'_eq2_2](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L455) | lemma | `subdifferentialWithinAt_eq_singleton`<br>`subdifferentialAt_add_eq_of_continuousAt` |
| OPTLIB-0042 | [ADMM_iter_process₁'_eq2_3](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L463) | lemma | `add_zero` |
| OPTLIB-0043 | [ADMM_iter_process₁'_eq1](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L469) | lemma | `subdifferentialAt_add_eq_of_continuousAt`<br>`subdifferentialWithinAt_eq_singleton` |
| OPTLIB-0044 | [ADMM_iter_process₁'](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L477) | lemma | `isMinOn_augmentedLagrangian_iff_subgradient`<br>`Set.add_mem_add` |
| OPTLIB-0045 | [set_add_assoc](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L487) | lemma | `add_assoc` |
| OPTLIB-0046 | [zero_in_add](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L512) | lemma | `Set.add_singleton`<br>`Set.image_add_right` |
| OPTLIB-0047 | [change_item](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L517) | lemma | `Set.add_singleton`<br>`Set.image_add_right`<br>`add_assoc` |
| OPTLIB-0048 | [ADMM_iter_process₁](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L524) | lemma | `ADMM.Proof.ADMM_iter_process₁（正式私有证明）` |
| OPTLIB-0049 | [ADMM_iter_process₂'_eq3_1'](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L535) | lemma | `hasGradientAt_const` |
| OPTLIB-0050 | [ADMM_iter_process₂'_eq3_1](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L540) | lemma | `subdifferentialWithinAt_eq_singleton`<br>`hasGradientAt_const` |
| OPTLIB-0051 | [ADMM_iter_process₂'_eq3_2'](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L547) | lemma | `ContinuousLinearMap.hasFDerivAt`<br>`ContinuousLinearMap.adjoint_inner_left`<br>`HasGradientAt.add_const` |
| OPTLIB-0052 | [inner_continuous2](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L566) | lemma | `ContinuousLinearMap.continuous`<br>`Continuous.inner`<br>`Continuous.add`<br>`Continuous.sub` |
| OPTLIB-0053 | [ADMM_iter_process₂'_eq3_2](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L575) | lemma | `subdifferentialWithinAt_eq_singleton` |
| OPTLIB-0054 | [ADMM_iter_process₂'_eq3_3'](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L582) | lemma | `ContinuousLinearMap.hasGradientAt_const_mul_norm_sub_sq` |
| OPTLIB-0055 | [ADMM_iter_process₂'_eq3_3](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L624) | lemma | `subdifferentialWithinAt_eq_singleton`<br>`ContinuousLinearMap.hasGradientAt_const_mul_norm_sub_sq` |
| OPTLIB-0056 | [ADMM_iter_process₂'_eq2_1'](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L630) | lemma | `augmentedLagrangian` |
| OPTLIB-0057 | [ADMM_iter_process₂'_eq2_1'_1](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L636) | lemma | `Eq.refl` |
| OPTLIB-0058 | [ADMM_iter_process₂'_eq2_1](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L642) | lemma | `subdifferentialAt_add_eq_of_continuousAt` |
| OPTLIB-0059 | [ADMM_iter_process₂'_eq2_2](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L657) | lemma | `subdifferentialWithinAt_eq_singleton`<br>`subdifferentialAt_add_eq_of_continuousAt` |
| OPTLIB-0060 | [ADMM_iter_process₂'_eq2_3](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L665) | lemma | `zero_add` |
| OPTLIB-0061 | [ADMM_iter_process₂'_eq1](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L671) | lemma | `subdifferentialAt_add_eq_of_continuousAt`<br>`subdifferentialWithinAt_eq_singleton` |
| OPTLIB-0062 | [ADMM_iter_process₂'](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L677) | lemma | `isMinOn_augmentedLagrangian_iff_subgradient`<br>`Set.add_mem_add` |
| OPTLIB-0063 | [ADMM_iter_process₂](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L686) | lemma | `ADMM.Proof.ADMM_iter_process₂（正式私有证明）` |
| OPTLIB-0064 | [u_inthesubgradient](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L697) | lemma | `ADMM.Proof.u_inthesubgradient（正式私有证明）` |
| OPTLIB-0065 | [v_inthesubgradient](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L758) | lemma | `ADMM.Proof.v_inthesubgradient（正式私有证明）` |
| OPTLIB-0066 | [Φ_isdescending_eq1](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L813) | lemma | `ADMM.Proof.Φ_isdescending_eq1（正式私有证明）` |
| OPTLIB-0067 | [Φ_isdescending_eq2](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L828) | lemma | `ADMM.Proof.Φ_isdescending_eq2（正式私有证明）` |
| OPTLIB-0068 | [Φ_isdescending_eq3](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L836) | lemma | `ADMM.Proof.Φ_isdescending_eq3（正式私有证明）` |
| OPTLIB-0069 | [Φ_isdescending_eq3'](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L846) | lemma | `ADMM.Proof.Φ_isdescending_eq3'（正式私有证明）` |
| OPTLIB-0070 | [subgradientAt_mono_u](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L853) | lemma | `ADMM.Proof.subgradientAt_mono_u（正式私有证明）` |
| OPTLIB-0071 | [subgradientAt_mono_v](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L863) | lemma | `ADMM.Proof.subgradientAt_mono_v（正式私有证明）` |
| OPTLIB-0072 | [expended_u_gt_zero](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L873) | lemma | `ADMM.Proof.expended_u_gt_zero（正式私有证明）` |
| OPTLIB-0073 | [expended_v_gt_zero](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L919) | lemma | `ADMM.Proof.expended_v_gt_zero（正式私有证明）` |
| OPTLIB-0074 | [starRingEnd_eq_R](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L944) | lemma | `ADMM.Proof.starRingEnd_eq_R（正式私有证明）` |
| OPTLIB-0075 | [expended_u_v_gt_zero](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L946) | lemma | `ADMM.Proof.expended_u_v_gt_zero（正式私有证明）` |
| OPTLIB-0076 | [substitution1](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L1000) | lemma | `ADMM.Proof.substitution1（正式私有证明）` |
| OPTLIB-0077 | [substitution2](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L1008) | lemma | `ADMM.Proof.substitution2（正式私有证明）` |
| OPTLIB-0078 | [Φ_isdescending_inequ1](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L1013) | lemma | `ADMM.Proof.Φ_isdescending_inequ1（正式私有证明）` |
| OPTLIB-0079 | [A'υ_inthesubgradient](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L1076) | lemma | `ADMM.Proof.A'υ_inthesubgradient（正式私有证明）` |
| OPTLIB-0080 | [Φ_isdescending_inequ2](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L1083) | lemma | `ADMM.Proof.Φ_isdescending_inequ2（正式私有证明）` |
| OPTLIB-0081 | [Φ_isdescending_inequ3](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L1100) | lemma | `ADMM.Proof.Φ_isdescending_inequ3（正式私有证明）` |
| OPTLIB-0082 | [Φ_isdescending_inequ4](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L1169) | lemma | `ADMM.Proof.Φ_isdescending_inequ4（正式私有证明）` |
| OPTLIB-0083 | [inner_eq_norm](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L1183) | lemma | `ADMM.Proof.inner_eq_norm（正式私有证明）` |
| OPTLIB-0084 | [Φ_isdescending_eq2'](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L1188) | lemma | `ADMM.Proof.Φ_isdescending_eq2'（正式私有证明）` |
| OPTLIB-0085 | [Φ_isdescending_inequ5'](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L1200) | lemma | `ADMM.Proof.Φ_isdescending_inequ5'（正式私有证明）` |
| OPTLIB-0086 | [Φ_isdescending_inequ5](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L1266) | lemma | `ADMM.energy_lower_bound` |
| OPTLIB-0087 | [basic_inequ₁'](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L1275) | lemma | `ADMM.Proof.basic_inequ₁'（正式私有证明）` |
| OPTLIB-0088 | [M_le](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L1290) | lemma | `ADMM.Proof.M_le（正式私有证明）` |
| OPTLIB-0089 | [Φ_isdescending_inequ6](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L1310) | lemma | `ADMM.Proof.Φ_isdescending_inequ6（正式私有证明）` |
| OPTLIB-0090 | [basic_inequ₂](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L1378) | lemma | `ADMM.Proof.basic_inequ₂（正式私有证明）` |
| OPTLIB-0091 | [Φ_isdescending_inequ7](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L1408) | lemma | `ADMM.Proof.Φ_isdescending_inequ7（正式私有证明）` |
| OPTLIB-0092 | [τ_segment](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L1471) | lemma | `ADMM.Proof.τ_segment（正式私有证明）` |
| OPTLIB-0093 | [τ_min1_1](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L1477) | lemma | `ADMM.Proof.τ_min1_1（正式私有证明）` |
| OPTLIB-0094 | [τ_min1_2](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L1484) | lemma | `ADMM.Proof.τ_min1_2（正式私有证明）` |
| OPTLIB-0095 | [τ_min2_1](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L1490) | lemma | `ADMM.Proof.τ_min2_1（正式私有证明）` |
| OPTLIB-0096 | [τ_min2_2](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L1500) | lemma | `ADMM.Proof.τ_min2_2（正式私有证明）` |
| OPTLIB-0097 | [τ_min3_1](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L1509) | lemma | `ADMM.Proof.τ_min3_1（正式私有证明）` |
| OPTLIB-0098 | [τ_min3_2](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L1519) | lemma | `ADMM.Proof.τ_min3_2（正式私有证明）` |
| OPTLIB-0099 | [Φ_isdescending](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L1528) | lemma | `ADMM.IsOrbit.potential_descent` |
## Optlib/Algorithm/ADMM/Scheme.lean

| ID | 原声明 | 类型 | 当前数学接口 / 组合资源 |
| --- | --- | --- | --- |
| OPTLIB-0100 | [OptProblem](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Scheme.lean#L19) | class | `OptlibRecovery.ADMMScheme.ProblemData` |
| OPTLIB-0101 | [Admm_sub_Isunique](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Scheme.lean#L32) | def | `OptlibRecovery.ADMMScheme.Admm_sub_Isunique` |
| OPTLIB-0102 | [Augmented_Lagrangian_Function](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Scheme.lean#L36) | def | `augmentedLagrangian` |
| OPTLIB-0103 | [ADMM](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Scheme.lean#L41) | class | `OptlibRecovery.ADMMScheme.OrbitData` |
| OPTLIB-0104 | [Convex_KKT](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Scheme.lean#L57) | class | `OptlibRecovery.ADMMScheme.dualKKTConditions` |
## Optlib/Algorithm/ADMM/Theroem_converge.lean

| ID | 原声明 | 类型 | 当前数学接口 / 组合资源 |
| --- | --- | --- | --- |
| OPTLIB-0105 | [inSet](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L49) | lemma | `ADMM.Proof.inSet（正式私有证明）` |
| OPTLIB-0106 | [nonneg_prime](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L52) | lemma | `ADMM.Proof.nonneg_prime（正式私有证明）` |
| OPTLIB-0107 | [nonneg₁](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L83) | lemma | `ADMM.Proof.nonneg₁（正式私有证明）` |
| OPTLIB-0108 | [nonneg₂](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L88) | lemma | `ADMM.Proof.nonneg₂（正式私有证明）` |
| OPTLIB-0109 | [Φ₁_nonneg](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L96) | lemma | `ADMM.Proof.Φ₁_nonneg（正式私有证明）` |
| OPTLIB-0110 | [Φ₂_nonneg](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L105) | lemma | `ADMM.Proof.Φ₂_nonneg（正式私有证明）` |
| OPTLIB-0111 | [big_is_ge_zero](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L114) | lemma | `ADMM.Proof.big_is_ge_zero（正式私有证明）` |
| OPTLIB-0112 | [Φ_is_monotone](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L123) | lemma | `ADMM.Proof.Φ_is_monotone（正式私有证明）` |
| OPTLIB-0113 | [nonneg₃](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L134) | lemma | `ADMM.Proof.nonneg₃（正式私有证明）` |
| OPTLIB-0114 | [Φ_is_nonneg](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L150) | lemma | `ADMM.Proof.Φ_is_nonneg（正式私有证明）` |
| OPTLIB-0115 | [Φ_bd_above](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L166) | lemma | `ADMM.Proof.Φ_bd_above（正式私有证明）` |
| OPTLIB-0116 | [Φ_isBounded'](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L184) | lemma | `ADMM.Proof.Φ_isBounded'（正式私有证明）` |
| OPTLIB-0117 | [Φ_isBounded](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L190) | lemma | `ADMM.Proof.Φ_isBounded（正式私有证明）` |
| OPTLIB-0118 | [ey_isBounded'](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L192) | lemma | `ADMM.Proof.ey_isBounded'（正式私有证明）` |
| OPTLIB-0119 | [ey_isBounded](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L232) | lemma | `ADMM.Proof.ey_isBounded（正式私有证明）` |
| OPTLIB-0120 | [unfold_Φ](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L234) | lemma | `ADMM.Proof.unfold_Φ（正式私有证明）` |
| OPTLIB-0121 | [tau_pos](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L240) | lemma | `ADMM.Proof.tau_pos（正式私有证明）` |
| OPTLIB-0122 | [rho_pos](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L242) | lemma | `ADMM.Proof.rho_pos（正式私有证明）` |
| OPTLIB-0123 | [zero_le_tau_mul_rho](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L244) | lemma | `ADMM.Proof.zero_le_tau_mul_rho（正式私有证明）` |
| OPTLIB-0124 | [max_tau_nonneg](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L248) | lemma | `ADMM.Proof.max_tau_nonneg（正式私有证明）` |
| OPTLIB-0125 | [max_tau_mul_nonneg](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L251) | lemma | `ADMM.Proof.max_tau_mul_nonneg（正式私有证明）` |
| OPTLIB-0126 | [ineq1](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L257) | lemma | `ADMM.Proof.ineq1（正式私有证明）` |
| OPTLIB-0127 | [Φn_isBounded](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L280) | lemma | `ADMM.Proof.Φn_isBounded（正式私有证明）` |
| OPTLIB-0128 | [A₂e₂_isBounded'](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L291) | lemma | `ADMM.Proof.A₂e₂_isBounded'（正式私有证明）` |
| OPTLIB-0129 | [A₂e₂_isBounded](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L328) | lemma | `ADMM.Proof.A₂e₂_isBounded（正式私有证明）` |
| OPTLIB-0130 | [Φ_sub_nonneg](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L331) | lemma | `ADMM.Proof.Φ_sub_nonneg（正式私有证明）` |
| OPTLIB-0131 | [ineq2](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L338) | lemma | `ADMM.Proof.ineq2（正式私有证明）` |
| OPTLIB-0132 | [A₁e₁_A₂e₂_isBounded'](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L340) | lemma | `ADMM.Proof.A₁e₁_A₂e₂_isBounded'（正式私有证明）` |
| OPTLIB-0133 | [A₁e₁_A₂e₂_isBounded](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L444) | lemma | `ADMM.Proof.A₁e₁_A₂e₂_isBounded（正式私有证明）` |
| OPTLIB-0134 | [A₁e₁_isBounded'](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L447) | lemma | `ADMM.Proof.A₁e₁_isBounded'（正式私有证明）` |
| OPTLIB-0135 | [A₁e₁_isBounded](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L491) | lemma | `ADMM.Proof.A₁e₁_isBounded（正式私有证明）` |
| OPTLIB-0136 | [open_mapping_e₁](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L494) | lemma | `ADMM.Proof.open_mapping_e₁（正式私有证明）` |
| OPTLIB-0137 | [open_mapping_e₂](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L501) | lemma | `ADMM.Proof.open_mapping_e₂（正式私有证明）` |
| OPTLIB-0138 | [x₁_isBounded'](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L508) | lemma | `ADMM.Proof.x₁_isBounded'（正式私有证明）` |
| OPTLIB-0139 | [x₁_isBounded](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L526) | lemma | `ADMM.Proof.x₁_isBounded（正式私有证明）` |
| OPTLIB-0140 | [x₂_isBounded'](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L530) | lemma | `ADMM.Proof.x₂_isBounded'（正式私有证明）` |
| OPTLIB-0141 | [x₂_isBounded](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L549) | lemma | `ADMM.Proof.x₂_isBounded（正式私有证明）` |
| OPTLIB-0142 | [y_isBounded'](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L553) | lemma | `ADMM.Proof.y_isBounded'（正式私有证明）` |
| OPTLIB-0143 | [y_isBounded](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L568) | lemma | `ADMM.Proof.y_isBounded（正式私有证明）` |
| OPTLIB-0144 | [times_eq](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L572) | lemma | `ADMM.Proof.times_eq（正式私有证明）` |
| OPTLIB-0145 | [xy_isBounded](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L585) | lemma | `ADMM.Proof.xy_isBounded（正式私有证明）` |
| OPTLIB-0146 | [Converge_Subseq](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L593) | structure | `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.Converge_Subseq` |
| OPTLIB-0147 | [Subseq](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L601) | def | `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.Subseq` |
| OPTLIB-0148 | [hphi_StrictMono](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L627) | lemma | `ADMM.Proof.hphi_StrictMono（正式私有证明）` |
| OPTLIB-0149 | [admm_nhds_prod_eq](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L630) | lemma | `ADMM.Proof.admm_nhds_prod_eq（正式私有证明）` |
| OPTLIB-0150 | [hconverge](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L633) | lemma | `ADMM.Proof.hconverge（正式私有证明）` |
| OPTLIB-0151 | [x₁_subseq_converge](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L639) | lemma | `ADMM.Proof.x₁_subseq_converge（正式私有证明）` |
| OPTLIB-0152 | [x₂_subseq_converge](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L642) | lemma | `ADMM.Proof.x₂_subseq_converge（正式私有证明）` |
| OPTLIB-0153 | [y_subseq_converge](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L645) | lemma | `ADMM.Proof.y_subseq_converge（正式私有证明）` |
| OPTLIB-0154 | [φ₁'](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L648) | def | `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.φ₁'` |
| OPTLIB-0155 | [φ₁_equ](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L654) | lemma | `ADMM.Proof.φ₁_equ（正式私有证明）` |
| OPTLIB-0156 | [x₁_subseq_converge'](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L663) | lemma | `ADMM.Proof.x₁_subseq_converge'（正式私有证明）` |
| OPTLIB-0157 | [x₂_subseq_converge'](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L669) | lemma | `ADMM.Proof.x₂_subseq_converge'（正式私有证明）` |
| OPTLIB-0158 | [Φ_Summable₁'](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L675) | lemma | `ADMM.Proof.Φ_Summable₁'（正式私有证明）` |
| OPTLIB-0159 | [Φ_isSummable](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L693) | lemma | `ADMM.Proof.Φ_isSummable（正式私有证明）` |
| OPTLIB-0160 | [summable_of_nonneg_of_le](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L701) | theorem | `ADMM.Proof.summable_of_nonneg_of_le（正式私有证明）` |
| OPTLIB-0161 | [Φ_inequ₁](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L715) | lemma | `ADMM.Proof.Φ_inequ₁（正式私有证明）` |
| OPTLIB-0162 | [Summable₁'](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L724) | lemma | `ADMM.Proof.Summable₁'（正式私有证明）` |
| OPTLIB-0163 | [Summable₁](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L733) | lemma | `ADMM.IsOrbit.summable_residual_sq` |
| OPTLIB-0164 | [Φ_inequ₂](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L748) | lemma | `ADMM.Proof.Φ_inequ₂（正式私有证明）` |
| OPTLIB-0165 | [Summable₂'](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L758) | lemma | `ADMM.Proof.Summable₂'（正式私有证明）` |
| OPTLIB-0166 | [Summable₂](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L768) | lemma | `ADMM.IsOrbit.summable_second_image_step_sq` |
| OPTLIB-0167 | [y_subseq_converge'](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L785) | lemma | `ADMM.Proof.y_subseq_converge'（正式私有证明）` |
| OPTLIB-0168 | [square_converge_zero₁](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L791) | lemma | `ADMM.Proof.square_converge_zero₁（正式私有证明）` |
| OPTLIB-0169 | [converge_zero₁](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L797) | lemma | `ADMM.Proof.converge_zero₁（正式私有证明）` |
| OPTLIB-0170 | [converge_zero₂](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L802) | lemma | `ADMM.Proof.converge_zero₂（正式私有证明）` |
| OPTLIB-0171 | [square_converge_zero₃](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L816) | lemma | `ADMM.Proof.square_converge_zero₃（正式私有证明）` |
| OPTLIB-0172 | [converge_zero₃](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L822) | lemma | `ADMM.Proof.converge_zero₃（正式私有证明）` |
| OPTLIB-0173 | [Seq_converge_zero₁](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L828) | lemma | `ADMM.Proof.Seq_converge_zero₁（正式私有证明）` |
| OPTLIB-0174 | [Seq_converge_zero₂](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L832) | lemma | `ADMM.Proof.Seq_converge_zero₂（正式私有证明）` |
| OPTLIB-0175 | [Seq_converge_zero₃](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L836) | lemma | `ADMM.Proof.Seq_converge_zero₃（正式私有证明）` |
| OPTLIB-0176 | [sub_Seq_converge_zero₁](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L840) | lemma | `ADMM.Proof.sub_Seq_converge_zero₁（正式私有证明）` |
| OPTLIB-0177 | [sub_Seq_converge_zero₂](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L852) | lemma | `ADMM.Proof.sub_Seq_converge_zero₂（正式私有证明）` |
| OPTLIB-0178 | [sub_Seq_converge_zero₃](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L863) | lemma | `ADMM.Proof.sub_Seq_converge_zero₃（正式私有证明）` |
| OPTLIB-0179 | [sub_Seq_converge_zero₃'](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L875) | lemma | `ADMM.Proof.sub_Seq_converge_zero₃'（正式私有证明）` |
| OPTLIB-0180 | [const_smul_subseq₁](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L887) | lemma | `ADMM.Proof.const_smul_subseq₁（正式私有证明）` |
| OPTLIB-0181 | [const_smul_subseq₂](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L892) | lemma | `ADMM.Proof.const_smul_subseq₂（正式私有证明）` |
| OPTLIB-0182 | [u_subseq_converge](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L903) | lemma | `ADMM.Proof.u_subseq_converge（正式私有证明）` |
| OPTLIB-0183 | [v_subseq_converge](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L920) | lemma | `ADMM.Proof.v_subseq_converge（正式私有证明）` |
| OPTLIB-0184 | [A₁'y_inthesubgradient](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L933) | lemma | `ADMM.Proof.A₁'y_inthesubgradient（正式私有证明）` |
| OPTLIB-0185 | [A₂'y_inthesubgradient](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L937) | lemma | `ADMM.Proof.A₂'y_inthesubgradient（正式私有证明）` |
| OPTLIB-0186 | [Satisfying_equational_constraint1'](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L942) | lemma | `ADMM.Proof.Satisfying_equational_constraint1'（正式私有证明）` |
| OPTLIB-0187 | [Satisfying_equational_constraint1](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L946) | lemma | `ADMM.Proof.Satisfying_equational_constraint1（正式私有证明）` |
| OPTLIB-0188 | [Satisfying_equational_constraint2'](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L953) | lemma | `ADMM.Proof.Satisfying_equational_constraint2'（正式私有证明）` |
| OPTLIB-0189 | [Satisfying_equational_constraint2](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L957) | lemma | `ADMM.Proof.Satisfying_equational_constraint2（正式私有证明）` |
| OPTLIB-0190 | [Satisfying_equational_constraint'](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L964) | lemma | `ADMM.Proof.Satisfying_equational_constraint'（正式私有证明）` |
| OPTLIB-0191 | [subconverge_zero₂](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L973) | lemma | `ADMM.Proof.subconverge_zero₂（正式私有证明）` |
| OPTLIB-0192 | [Satisfying_equational_constraint_norm](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L979) | lemma | `ADMM.Proof.Satisfying_equational_constraint_norm（正式私有证明）` |
| OPTLIB-0193 | [Satisfying_equational_constraint](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L984) | lemma | `ADMM.Proof.Satisfying_equational_constraint（正式私有证明）` |
| OPTLIB-0194 | [Iskktpair](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L990) | lemma | `ADMM.Proof.Iskktpair（正式私有证明）` |
| OPTLIB-0195 | [admm_kkt₁](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L1008) | def | `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.admm_kkt₁` |
| OPTLIB-0196 | [e₁_subseq_converge_zero](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L1013) | lemma | `ADMM.Proof.e₁_subseq_converge_zero（正式私有证明）` |
| OPTLIB-0197 | [e₂_subseq_converge_zero](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L1023) | lemma | `ADMM.Proof.e₂_subseq_converge_zero（正式私有证明）` |
| OPTLIB-0198 | [ey_subseq_converge_zero](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L1033) | lemma | `ADMM.Proof.ey_subseq_converge_zero（正式私有证明）` |
| OPTLIB-0199 | [nrm_ey_subseq_converge_zero](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L1042) | lemma | `ADMM.Proof.nrm_ey_subseq_converge_zero（正式私有证明）` |
| OPTLIB-0200 | [sqnrm_ey_subseq_converge_zero](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L1047) | lemma | `ADMM.Proof.sqnrm_ey_subseq_converge_zero（正式私有证明）` |
| OPTLIB-0201 | [const_sqnrm_ey_subseq_converge_zero](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L1052) | lemma | `ADMM.Proof.const_sqnrm_ey_subseq_converge_zero（正式私有证明）` |
| OPTLIB-0202 | [A₁e₁_subseq_converge_zero](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L1058) | lemma | `ADMM.Proof.A₁e₁_subseq_converge_zero（正式私有证明）` |
| OPTLIB-0203 | [A₂e₂_subseq_converge_zero](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L1065) | lemma | `ADMM.Proof.A₂e₂_subseq_converge_zero（正式私有证明）` |
| OPTLIB-0204 | [nrm_A₂e₂_subseq_converge_zero](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L1072) | lemma | `ADMM.Proof.nrm_A₂e₂_subseq_converge_zero（正式私有证明）` |
| OPTLIB-0205 | [sqnrm_A₂e₂_subseq_converge_zero](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L1077) | lemma | `ADMM.Proof.sqnrm_A₂e₂_subseq_converge_zero（正式私有证明）` |
| OPTLIB-0206 | [const_sqnrm_A₂e₂_subseq_converge_zero](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L1082) | lemma | `ADMM.Proof.const_sqnrm_A₂e₂_subseq_converge_zero（正式私有证明）` |
| OPTLIB-0207 | [A₁e₁_A₂e₂_subseq_converge_zero](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L1088) | lemma | `ADMM.Proof.A₁e₁_A₂e₂_subseq_converge_zero（正式私有证明）` |
| OPTLIB-0208 | [nrm_A₁e₁_A₂e₂_subseq_converge_zero](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L1094) | lemma | `ADMM.Proof.nrm_A₁e₁_A₂e₂_subseq_converge_zero（正式私有证明）` |
| OPTLIB-0209 | [sqnrm_A₁e₁_A₂e₂_subseq_converge_zero](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L1099) | lemma | `ADMM.Proof.sqnrm_A₁e₁_A₂e₂_subseq_converge_zero（正式私有证明）` |
| OPTLIB-0210 | [const_sqnrm_A₁e₁_A₂e₂_subseq_converge_zero](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L1104) | lemma | `ADMM.Proof.const_sqnrm_A₁e₁_A₂e₂_subseq_converge_zero（正式私有证明）` |
| OPTLIB-0211 | [Φ_subseq_converge_zero](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L1110) | lemma | `ADMM.Proof.Φ_subseq_converge_zero（正式私有证明）` |
| OPTLIB-0212 | [Φ_ge](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L1123) | lemma | `ADMM.Proof.Φ_ge（正式私有证明）` |
| OPTLIB-0213 | [Φ_bddbelow](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L1131) | lemma | `ADMM.Proof.Φ_bddbelow（正式私有证明）` |
| OPTLIB-0214 | [Φ_le](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L1139) | lemma | `ADMM.Proof.Φ_le（正式私有证明）` |
| OPTLIB-0215 | [Φ_converge_zero'''](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L1151) | lemma | `ADMM.Proof.Φ_converge_zero'''（正式私有证明）` |
| OPTLIB-0216 | [Φ_converge_zero''](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L1160) | lemma | `ADMM.Proof.Φ_converge_zero''（正式私有证明）` |
| OPTLIB-0217 | [Φ_converge_zero'](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L1164) | lemma | `ADMM.Proof.Φ_converge_zero'（正式私有证明）` |
| OPTLIB-0218 | [Φ_isMono](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L1169) | lemma | `ADMM.Proof.Φ_isMono（正式私有证明）` |
| OPTLIB-0219 | [Φ_converge_zero](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L1175) | lemma | `ADMM.Proof.Φ_converge_zero（正式私有证明）` |
| OPTLIB-0220 | [A₂e₂_le_Φ](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L1181) | lemma | `ADMM.Proof.A₂e₂_le_Φ（正式私有证明）` |
| OPTLIB-0221 | [A₂e₂_le_Φ'](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L1203) | lemma | `ADMM.Proof.A₂e₂_le_Φ'（正式私有证明）` |
| OPTLIB-0222 | [A₂e₂_pow_converge_zero](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L1209) | lemma | `ADMM.Proof.A₂e₂_pow_converge_zero（正式私有证明）` |
| OPTLIB-0223 | [A₂e₂_converge_zero](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L1220) | lemma | `ADMM.Proof.A₂e₂_converge_zero（正式私有证明）` |
| OPTLIB-0224 | [A₁e₁_converge_zero](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L1226) | lemma | `ADMM.Proof.A₁e₁_converge_zero（正式私有证明）` |
| OPTLIB-0225 | [A₁e₁_converge_zero'](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L1249) | lemma | `ADMM.Proof.A₁e₁_converge_zero'（正式私有证明）` |
| OPTLIB-0226 | [CA₁e₁_converge_zero](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L1255) | lemma | `ADMM.Proof.CA₁e₁_converge_zero（正式私有证明）` |
| OPTLIB-0227 | [CA₂e₂_converge_zero](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L1261) | lemma | `ADMM.Proof.CA₂e₂_converge_zero（正式私有证明）` |
| OPTLIB-0228 | [e₁_converge_zero](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L1267) | lemma | `ADMM.Proof.e₁_converge_zero（正式私有证明）` |
| OPTLIB-0229 | [e₂_converge_zero](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L1273) | lemma | `ADMM.Proof.e₂_converge_zero（正式私有证明）` |
| OPTLIB-0230 | [ey_le_Φ](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L1279) | lemma | `ADMM.Proof.ey_le_Φ（正式私有证明）` |
| OPTLIB-0231 | [ey_le_Φ'](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L1294) | lemma | `ADMM.Proof.ey_le_Φ'（正式私有证明）` |
| OPTLIB-0232 | [const_φ_converge_zero](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L1304) | lemma | `ADMM.Proof.const_φ_converge_zero（正式私有证明）` |
| OPTLIB-0233 | [ey_sqnrm_converge_zero](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L1309) | lemma | `ADMM.Proof.ey_sqnrm_converge_zero（正式私有证明）` |
| OPTLIB-0234 | [ey_nrm_converge_zero](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L1315) | lemma | `ADMM.Proof.ey_nrm_converge_zero（正式私有证明）` |
| OPTLIB-0235 | [ey_converge_zero](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L1322) | lemma | `ADMM.Proof.ey_converge_zero（正式私有证明）` |
| OPTLIB-0236 | [x₁_converge](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L1328) | lemma | `ADMM.Proof.x₁_converge（正式私有证明）` |
| OPTLIB-0237 | [x₂_converge](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L1335) | lemma | `ADMM.Proof.x₂_converge（正式私有证明）` |
| OPTLIB-0238 | [y_converge](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L1342) | lemma | `ADMM.Proof.y_converge（正式私有证明）` |
| OPTLIB-0239 | [ADMM_convergence](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Theroem_converge.lean#L1350) | theorem | `ADMM.IsOrbit.exists_kkt_tendsto` |
## Optlib/Algorithm/BCD/Convergence.lean

| ID | 原声明 | 类型 | 当前数学接口 / 组合资源 |
| --- | --- | --- | --- |
| OPTLIB-0240 | [limit_set](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/BCD/Convergence.lean#L30) | def | `OptlibRecovery.BCDConvergence.limit_set` |
| OPTLIB-0241 | [infEdist_bound](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/BCD/Convergence.lean#L39) | lemma | `Metric.infEDist_le_edist_of_mem` |
| OPTLIB-0242 | [f_subdiff_block](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/BCD/Convergence.lean#L55) | lemma | `ContinuousLinearMap.comp_mem_frechetSubdifferentialAt`<br>`add_mem_frechetSubdifferentialAt` |
| OPTLIB-0243 | [PALM_Descent](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/BCD/Convergence.lean#L82) | theorem | `proximal_descent_of_quadratic_upper_model`<br>`is_l_smooth_on.upper_bound`<br>`is_l_smooth_on_iff_lipschitzOnWith_gradient` |
| OPTLIB-0244 | [Sufficient_Descent1](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/BCD/Convergence.lean#L112) | theorem | `BCD.IsOrbit.descent_with_coefficient` |
| OPTLIB-0245 | [Sufficient_Descent2](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/BCD/Convergence.lean#L162) | theorem | `BCD.IsOrbit.descent_with_coefficient` |
| OPTLIB-0246 | [Sufficient_Descent3](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/BCD/Convergence.lean#L171) | theorem | `BCD.IsOrbit.summable_step_squares`<br>`HasSum.tendsto_sum_nat` |
| OPTLIB-0247 | [Sufficient_Descent4](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/BCD/Convergence.lean#L218) | theorem | `BCD.IsOrbit.summable_step_squares`<br>`Summable.tendsto_atTop_zero`<br>`Filter.Tendsto.sqrt` |
| OPTLIB-0248 | [Ψ_subdiff_bound](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/BCD/Convergence.lean#L255) | theorem | `BCD.IsOrbit.exists_frechet_subgradient_bound` |
| OPTLIB-0249 | [StrictMono_nat](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/BCD/Convergence.lean#L360) | lemma | `StrictMono.id_le` |
| OPTLIB-0250 | [final](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/BCD/Convergence.lean#L362) | lemma | `StrictMono.id_le` |
| OPTLIB-0251 | [fconv](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/BCD/Convergence.lean#L372) | lemma | `BCD.IsOrbit.tendsto_values_subseq` |
| OPTLIB-0252 | [gconv](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/BCD/Convergence.lean#L548) | lemma | `BCD.IsOrbit.tendsto_values_subseq` |
| OPTLIB-0253 | [psiconv](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/BCD/Convergence.lean#L804) | theorem | `BCD.IsOrbit.tendsto_values_subseq` |
| OPTLIB-0254 | [limitset_property_1](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/BCD/Convergence.lean#L814) | lemma | `BCD.IsOrbit.isCritical_of_mapClusterPt` |
| OPTLIB-0255 | [limitset_property_2](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/BCD/Convergence.lean#L871) | lemma | `Bornology.IsBounded.isCompact_closure`<br>`IsCompact.tendsto_nhdsSet_of_mapClusterPt`<br>`Metric.continuous_infDist_pt`<br>`Metric.infDist_zero_of_mem` |
| OPTLIB-0256 | [limitset_property_3](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/BCD/Convergence.lean#L906) | lemma | `Bornology.IsBounded.isCompact_closure`<br>`isClosed_setOf_clusterPt`<br>`Bornology.IsBounded.isConnected_setOf_mapClusterPt`<br>`BCD.IsOrbit.summable_step_squares`<br>`Summable.tendsto_atTop_zero`<br>`Filter.Tendsto.sqrt` |
| OPTLIB-0257 | [limitset_property_4](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/BCD/Convergence.lean#L1080) | lemma | `BCD.IsOrbit.tendsto_values_subseq` |
| OPTLIB-0258 | [concave_deriv_bound](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/BCD/Convergence.lean#L1107) | lemma | `ConcaveOn.slope_le_deriv`<br>`ConcaveOn.deriv_le_slope` |
| OPTLIB-0259 | [sq_le_mul_le_mean](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/BCD/Convergence.lean#L1124) | lemma | `four_mul_le_sq_add`<br>`le_of_sq_le_sq` |
| OPTLIB-0260 | [ENNReal.mul_pos_real](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/BCD/Convergence.lean#L1130) | lemma | `ENNReal.toReal_mono`<br>`ENNReal.mul_ne_top`<br>`ENNReal.toReal_ofReal_mul` |
| OPTLIB-0261 | [Limited_length](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/BCD/Convergence.lean#L1138) | theorem | `BCD.IsOrbit.sufficient_descent`<br>`BCD.IsOrbit.summable_step_squares`<br>`BCD.IsOrbit.exists_frechet_subgradient_bound`<br>`BCD.IsOrbit.summable_steps`<br>`WithLp.equiv.eq_1`<br>`WithLp.fst.eq_1`<br>`WithLp.snd.eq_1` |
| OPTLIB-0262 | [Convergence_to_critpt](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/BCD/Convergence.lean#L1373) | theorem | `BCD.IsOrbit.tendsto_critical` |
## Optlib/Algorithm/BCD/Scheme.lean

| ID | 原声明 | 类型 | 当前数学接口 / 组合资源 |
| --- | --- | --- | --- |
| OPTLIB-0263 | [diff_from_l2](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/BCD/Scheme.lean#L35) | lemma | `Differentiable.comp`<br>`ContinuousLinearEquiv.differentiable`<br>`Differentiable.prodMk` |
| OPTLIB-0264 | [diff_prod₁](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/BCD/Scheme.lean#L40) | theorem | `Differentiable.comp`<br>`ContinuousLinearEquiv.differentiable`<br>`Differentiable.prodMk` |
| OPTLIB-0265 | [diff_prod₂](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/BCD/Scheme.lean#L45) | theorem | `Differentiable.comp`<br>`ContinuousLinearEquiv.differentiable`<br>`Differentiable.prodMk` |
| OPTLIB-0266 | [grad_fst](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/BCD/Scheme.lean#L62) | def | `OptlibRecovery.BCDScheme.grad_fst` |
| OPTLIB-0267 | [grad_fun_fst](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/BCD/Scheme.lean#L65) | def | `OptlibRecovery.BCDScheme.grad_fun_fst` |
| OPTLIB-0268 | [grad_snd](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/BCD/Scheme.lean#L68) | def | `OptlibRecovery.BCDScheme.grad_snd` |
| OPTLIB-0269 | [grad_fun_snd](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/BCD/Scheme.lean#L71) | def | `OptlibRecovery.BCDScheme.grad_fun_snd` |
| OPTLIB-0270 | [grad_comp](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/BCD/Scheme.lean#L74) | def | `OptlibRecovery.BCDScheme.grad_comp` |
| OPTLIB-0271 | [grad_fun_comp](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/BCD/Scheme.lean#L78) | def | `OptlibRecovery.BCDScheme.grad_fun_comp` |
| OPTLIB-0272 | [grad_fst_eq](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/BCD/Scheme.lean#L80) | theorem | `WithLp.gradient_fst_eq_slice`<br>`gradient.congr_simp` |
| OPTLIB-0273 | [grad_snd_eq](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/BCD/Scheme.lean#L107) | theorem | `WithLp.gradient_snd_eq_slice` |
| OPTLIB-0274 | [grad_eq_block_grad](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/BCD/Scheme.lean#L136) | theorem | `WithLp.gradient_fst_eq_slice`<br>`WithLp.gradient_snd_eq_slice` |
| OPTLIB-0275 | [lip_grad_fst_of_lip](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/BCD/Scheme.lean#L143) | theorem | `WithLp.lipschitzWith_gradient_fst_slice` |
| OPTLIB-0276 | [lip_grad_snd_of_lip](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/BCD/Scheme.lean#L153) | theorem | `WithLp.lipschitzWith_gradient_snd_slice` |
| OPTLIB-0277 | [Proper_Prod](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/BCD/Scheme.lean#L175) | instance | `OptlibRecovery.BCDScheme.Proper_Prod` |
| OPTLIB-0278 | [ProblemData](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/BCD/Scheme.lean#L194) | class | `OptlibRecovery.BCDScheme.ProblemData` |
| OPTLIB-0279 | [BCD](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/BCD/Scheme.lean#L206) | structure | `OptlibRecovery.BCDScheme.BCD` |
| OPTLIB-0280 | [BCD.z](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/BCD/Scheme.lean#L220) | def | `OptlibRecovery.BCDScheme.BCD.z` |
| OPTLIB-0281 | [BCD.ψ](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/BCD/Scheme.lean#L224) | def | `OptlibRecovery.BCDScheme.BCD.ψ` |
| OPTLIB-0282 | [BCD.Hdiff](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/BCD/Scheme.lean#L229) | lemma | `ContDiff.differentiable` |
| OPTLIB-0283 | [comp_norm_le](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/BCD/Scheme.lean#L234) | lemma | `norm_fst_le`<br>`norm_snd_le` |
| OPTLIB-0284 | [BCD.cpos](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/BCD/Scheme.lean#L238) | lemma | `div_pos`<br>`mul_pos` |
| OPTLIB-0285 | [BCD.dpos](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/BCD/Scheme.lean#L245) | lemma | `div_pos`<br>`mul_pos` |
| OPTLIB-0286 | [sub_prod](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/BCD/Scheme.lean#L253) | lemma | `WithLp.toLp_sub`<br>`Prod.mk_sub_mk` |
| OPTLIB-0287 | [BCD.A_kx](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/BCD/Scheme.lean#L257) | def | `OptlibRecovery.BCDScheme.BCD.A_kx` |
| OPTLIB-0288 | [BCD.A_ky](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/BCD/Scheme.lean#L260) | def | `OptlibRecovery.BCDScheme.BCD.A_ky` |
| OPTLIB-0289 | [BCD.A_k](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/BCD/Scheme.lean#L263) | def | `OptlibRecovery.BCDScheme.BCD.A_k` |
| OPTLIB-0290 | [BCD.subdiff](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/BCD/Scheme.lean#L266) | def | `OptlibRecovery.BCDScheme.BCD.subdiff` |
| OPTLIB-0291 | [BCD.lip₁](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/BCD/Scheme.lean#L278) | theorem | `WithLp.gradient_fst_eq_slice`<br>`WithLp.gradient_snd_eq_slice` |
| OPTLIB-0292 | [BCD.coordinate_lip](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/BCD/Scheme.lean#L283) | theorem | `WithLp.lipschitzWith_gradient_fst_slice`<br>`WithLp.lipschitzWith_gradient_snd_slice`<br>`WithLp.norm_toLp_fst`<br>`WithLp.norm_toLp_snd` |
## Optlib/Algorithm/GD/GradientDescent.lean

| ID | 原声明 | 类型 | 当前数学接口 / 组合资源 |
| --- | --- | --- | --- |
| OPTLIB-0293 | [mono_sum_prop_primal](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/GD/GradientDescent.lean#L32) | lemma | `Finset.card_nsmul_le_sum`<br>`antitone_nat_of_succ_le` |
| OPTLIB-0294 | [mono_sum_prop_primal'](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/GD/GradientDescent.lean#L49) | lemma | `Finset.card_nsmul_le_sum`<br>`antitone_nat_of_succ_le` |
| OPTLIB-0295 | [mono_sum_prop](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/GD/GradientDescent.lean#L65) | lemma | `Finset.card_nsmul_le_sum`<br>`antitone_nat_of_succ_le` |
| OPTLIB-0296 | [GradientDescent](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/GD/GradientDescent.lean#L91) | class | `OptlibRecovery.GD.variableDataEquiv` |
| OPTLIB-0297 | [Gradient_Descent_fix_stepsize](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/GD/GradientDescent.lean#L97) | class | `OptlibRecovery.GD.fixedDataEquiv` |
| OPTLIB-0298 | [OPTLIB-0298](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/GD/GradientDescent.lean#L103) | instance | `OptlibRecovery.GD.fixedToVariable` |
| OPTLIB-0299 | [convex_function](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/GD/GradientDescent.lean#L124) | lemma | `ConvexOn.firstOrder_of_hasFDerivAt` |
| OPTLIB-0300 | [convex_lipschitz](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/GD/GradientDescent.lean#L133) | lemma | `is_l_smooth_on.gradient_step_upper_bound` |
| OPTLIB-0301 | [point_descent_for_convex](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/GD/GradientDescent.lean#L157) | lemma | `is_l_smooth_on.gradient_step_potential` |
| OPTLIB-0302 | [gradient_method](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/GD/GradientDescent.lean#L198) | lemma | `is_l_smooth_on.gradient_descent_rate` |
## Optlib/Algorithm/GD/GradientDescentStronglyConvex.lean

| ID | 原声明 | 类型 | 当前数学接口 / 组合资源 |
| --- | --- | --- | --- |
| OPTLIB-0303 | [Strong_convex_Lipschitz_smooth](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/GD/GradientDescentStronglyConvex.lean#L32) | theorem | `is_l_smooth_on.strongConvex_gradient_pairing` |
| OPTLIB-0304 | [lipschitz_derivxm_eq_zero](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/GD/GradientDescentStronglyConvex.lean#L126) | lemma | `IsLocalMin.hasFDerivAt_eq_zero` |
| OPTLIB-0305 | [gradient_method_strong_convex](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/GD/GradientDescentStronglyConvex.lean#L140) | lemma | `is_l_smooth_on.strongConvex_gradient_descent_rate` |
## Optlib/Algorithm/LASSO.lean

| ID | 原声明 | 类型 | 当前数学接口 / 组合资源 |
| --- | --- | --- | --- |
| OPTLIB-0306 | [dot_mul_eq_transpose_mul_dot](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/LASSO.lean#L37) | lemma | `Matrix.dotProduct_mulVec` |
| OPTLIB-0307 | [mulVec_sub](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/LASSO.lean#L43) | lemma | `Matrix.mulVec_sub` |
| OPTLIB-0308 | [norm2eq_dot](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/LASSO.lean#L48) | lemma | `EuclideanSpace.inner_eq_star_dotProduct` |
| OPTLIB-0309 | [real_inner_eq_dot](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/LASSO.lean#L56) | lemma | `EuclideanSpace.inner_eq_star_dotProduct` |
| OPTLIB-0310 | [quadratic_gradient](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/LASSO.lean#L61) | lemma | `ContinuousLinearMap.hasGradientAt_const_mul_norm_sub_sq`<br>`Matrix.toEuclideanLin_conjTranspose_eq_adjoint`<br>`LinearMap.adjoint_toContinuousLinearMap` |
| OPTLIB-0311 | [linear_gradient](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/LASSO.lean#L115) | lemma | `ContinuousLinearMap.hasFDerivAt`<br>`Matrix.toEuclideanLin_conjTranspose_eq_adjoint`<br>`LinearMap.adjoint_toContinuousLinearMap` |
| OPTLIB-0312 | [affine_sq_gradient](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/LASSO.lean#L131) | theorem | `ContinuousLinearMap.hasGradientAt_const_mul_norm_sub_sq`<br>`Matrix.toEuclideanLin_conjTranspose_eq_adjoint`<br>`LinearMap.adjoint_toContinuousLinearMap` |
| OPTLIB-0313 | [affine_sq_convex](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/LASSO.lean#L163) | lemma | `ConvexOn.pow`<br>`convexOn_dist`<br>`ConvexOn.smul`<br>`ConvexOn.comp_linearMap` |
| OPTLIB-0314 | [norm_one_convex](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/LASSO.lean#L176) | lemma | `convexOn_univ_norm`<br>`ConvexOn.comp_linearMap`<br>`PiLp.norm_eq_of_L1` |
| OPTLIB-0315 | [real_sign_mul_abs](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/LASSO.lean#L191) | lemma | `sign_mul_abs` |
| OPTLIB-0316 | [norm_one_proximal](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/LASSO.lean#L204) | theorem | `mem_prox_separableSum_iff`<br>`prox_absolute_value_penalty_eq_singleton_soft_thresholding`<br>`mem_prox_toEReal_iff` |
| OPTLIB-0317 | [Transpose_mul_self_eq_zero](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/LASSO.lean#L283) | lemma | `Matrix.conjTranspose_mul_self_eq_zero` |
| OPTLIB-0318 | [LASSO](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/LASSO.lean#L300) | structure | `OptlibRecovery.LassoData.FixedData` |
| OPTLIB-0319 | [OPTLIB-0319](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/LASSO.lean#L315) | instance | `OptlibRecovery.LassoData.toPG` |
| OPTLIB-0320 | [LASSO_converge](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/LASSO.lean#L410) | theorem | `is_l_smooth_on.proximal_gradient_rate` |
## Optlib/Algorithm/Nesterov/NesterovAccelerationFirst.lean

| ID | 原声明 | 类型 | 当前数学接口 / 组合资源 |
| --- | --- | --- | --- |
| OPTLIB-0321 | [Nesterov_first](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/Nesterov/NesterovAccelerationFirst.lean#L28) | class | `OptlibRecovery.NesterovFirst.ExplicitData` |
| OPTLIB-0322 | [Nesterov_first_converge](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/Nesterov/NesterovAccelerationFirst.lean#L41) | theorem | `is_l_smooth_on.accelerated_proximal_gradient_rate` |
| OPTLIB-0323 | [Nesterov_first_fix_stepsize](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/Nesterov/NesterovAccelerationFirst.lean#L295) | class | `OptlibRecovery.NesterovFirst.FixedData` |
| OPTLIB-0324 | [OPTLIB-0324](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/Nesterov/NesterovAccelerationFirst.lean#L304) | instance | `OptlibRecovery.NesterovFirst.fixedToVariable` |
| OPTLIB-0325 | [Nesterov_first_fix_stepsize_converge](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/Nesterov/NesterovAccelerationFirst.lean#L333) | theorem | `is_l_smooth_on.accelerated_proximal_gradient_rate` |
## Optlib/Algorithm/Nesterov/NesterovAccelerationSecond.lean

| ID | 原声明 | 类型 | 当前数学接口 / 组合资源 |
| --- | --- | --- | --- |
| OPTLIB-0326 | [Nesterov_second](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/Nesterov/NesterovAccelerationSecond.lean#L29) | class | `OptlibRecovery.NesterovSecond.ExplicitData` |
| OPTLIB-0327 | [Nesterov_second_convergence](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/Nesterov/NesterovAccelerationSecond.lean#L44) | theorem | `is_l_smooth_on.averaged_proximal_gradient_rate` |
| OPTLIB-0328 | [Nesterov_second_fix_stepsize](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/Nesterov/NesterovAccelerationSecond.lean#L370) | class | `OptlibRecovery.NesterovSecond.FixedData` |
| OPTLIB-0329 | [OPTLIB-0329](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/Nesterov/NesterovAccelerationSecond.lean#L381) | instance | `OptlibRecovery.NesterovSecond.fixedToVariable` |
| OPTLIB-0330 | [Nesterov_second_fix_stepsize_converge](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/Nesterov/NesterovAccelerationSecond.lean#L424) | theorem | `is_l_smooth_on.averaged_proximal_gradient_rate` |
## Optlib/Algorithm/Nesterov/NesterovSmooth.lean

| ID | 原声明 | 类型 | 当前数学接口 / 组合资源 |
| --- | --- | --- | --- |
| OPTLIB-0331 | [Nesterov](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/Nesterov/NesterovSmooth.lean#L24) | class | `OptlibRecovery.NesterovSmooth.ExplicitData` |
| OPTLIB-0332 | [one_iter](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/Nesterov/NesterovSmooth.lean#L35) | lemma | `is_l_smooth_on.accelerated_gradient_step_potential` |
| OPTLIB-0333 | [nesterov_algorithm_smooth](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/Nesterov/NesterovSmooth.lean#L164) | theorem | `is_l_smooth_on.accelerated_gradient_rate` |
## Optlib/Algorithm/ProximalGradient.lean

| ID | 原声明 | 类型 | 当前数学接口 / 组合资源 |
| --- | --- | --- | --- |
| OPTLIB-0334 | [proximal_gradient_method](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ProximalGradient.lean#L29) | class | `OptlibRecovery.PG.ExplicitData` |
| OPTLIB-0335 | [proximal_gradient_method_converge](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ProximalGradient.lean#L39) | theorem | `is_l_smooth_on.proximal_gradient_rate` |
## Optlib/Algorithm/SubgradientMethod.lean

| ID | 原声明 | 类型 | 当前数学接口 / 组合资源 |
| --- | --- | --- | --- |
| OPTLIB-0336 | [bounded_subgradient_to_Lipschitz](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/SubgradientMethod.lean#L34) | theorem | `ConvexOn.innerProductSubdifferentialWithinAt_nonempty`<br>`innerProductSubdifferentialWithinAt_univ`<br>`lipschitzWith_of_subdifferentialAt_norm_le` |
| OPTLIB-0337 | [Lipschitz_to_bounded_subgradient](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/SubgradientMethod.lean#L81) | theorem | `LipschitzWith.norm_le_of_mem_subdifferentialAt` |
| OPTLIB-0338 | [bounded_subgradient_iff_Lipschitz](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/SubgradientMethod.lean#L121) | theorem | `ConvexOn.innerProductSubdifferentialWithinAt_nonempty`<br>`innerProductSubdifferentialWithinAt_univ`<br>`lipschitzWith_of_subdifferentialAt_norm_le`<br>`LipschitzWith.norm_le_of_mem_subdifferentialAt` |
| OPTLIB-0339 | [subgradient_method](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/SubgradientMethod.lean#L137) | class | `OptlibRecovery.SubgradientMethod.subgradient_method` |
| OPTLIB-0340 | [subgradient_method_converge](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/SubgradientMethod.lean#L149) | theorem | `subgradient_running_best_bound` |
| OPTLIB-0341 | [subgradient_method_fix_step_size](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/SubgradientMethod.lean#L235) | theorem | `subgradient_running_best_fixed_step` |
| OPTLIB-0342 | [subgradient_method_fixed_distance](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/SubgradientMethod.lean#L260) | theorem | `subgradient_running_best_fixed_distance` |
| OPTLIB-0343 | [subgradient_method_diminishing_step_size](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/SubgradientMethod.lean#L380) | lemma | `subgradient_best_value_tendsto`<br>`LipschitzWith.norm_le_of_mem_subdifferentialAt`<br>`tendsto_add_atTop_iff_nat` |
## Optlib/Convex/BanachSubgradient.lean

| ID | 原声明 | 类型 | 当前数学接口 / 组合资源 |
| --- | --- | --- | --- |
| OPTLIB-0344 | [EpigraphInterior_existence](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/BanachSubgradient.lean#L18) | lemma | `mem_interior_epigraph_of_continuousAt` |
| OPTLIB-0345 | [mem_epi_frontier](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/BanachSubgradient.lean#L33) | lemma | `mem_frontier_epigraph` |
| OPTLIB-0346 | [Continuous_epi_open](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/BanachSubgradient.lean#L54) | lemma | `isOpen_lt` |
| OPTLIB-0347 | [Banach_HasSubgradientAt](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/BanachSubgradient.lean#L75) | def | `subdifferentialWithinAt` |
| OPTLIB-0348 | [Banach_HasSubgradientWithinAt](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/BanachSubgradient.lean#L78) | def | `subdifferentialWithinAt` |
| OPTLIB-0349 | [Banach_SubderivAt](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/BanachSubgradient.lean#L82) | def | `subdifferentialWithinAt` |
| OPTLIB-0350 | [Banach_SubderivWithinAt](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/BanachSubgradient.lean#L85) | def | `subdifferentialWithinAt` |
| OPTLIB-0351 | [Epi](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/BanachSubgradient.lean#L88) | def | `OptlibRecovery.Banach.Epi` |
| OPTLIB-0352 | [Banach_SubderivWithinAt.Nonempty](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/BanachSubgradient.lean#L91) | theorem | `ConvexOn.subdifferentialWithinAt_nonempty` |
## Optlib/Convex/ClosedCone.lean

| ID | 原声明 | 类型 | 当前数学接口 / 组合资源 |
| --- | --- | --- | --- |
| OPTLIB-0353 | [quadrant'](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ClosedCone.lean#L30) | def | `Set.Ici` |
| OPTLIB-0354 | [cone'](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ClosedCone.lean#L34) | def | `PointedCone.hull` |
| OPTLIB-0355 | [cone_trans](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ClosedCone.lean#L38) | lemma | `Submodule.mem_span_range_iff_exists_fun`<br>`Submodule.mem_span_image_finset_iff_exists_fun'` |
| OPTLIB-0356 | [cone_subset_of_idx_subset'](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ClosedCone.lean#L59) | lemma | `Submodule.span_mono`<br>`Set.image_mono` |
| OPTLIB-0357 | [cone_eq_finite_union](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ClosedCone.lean#L71) | lemma | `PointedCone.isClosed_hull_finset_image` |
| OPTLIB-0358 | [closed_conic_idp](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ClosedCone.lean#L105) | lemma | `PointedCone.isClosed_hull_finset_image` |
| OPTLIB-0359 | [closed_conic](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ClosedCone.lean#L155) | theorem | `PointedCone.isClosed_hull_finset_image` |
## Optlib/Convex/ConicCaratheodory.lean

| ID | 原声明 | 类型 | 当前数学接口 / 组合资源 |
| --- | --- | --- | --- |
| OPTLIB-0360 | [quadrant](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ConicCaratheodory.lean#L23) | def | `Set.Ici` |
| OPTLIB-0361 | [coe](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ConicCaratheodory.lean#L26) | def | `Subtype.val` |
| OPTLIB-0362 | [cone](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ConicCaratheodory.lean#L29) | def | `PointedCone.hull` |
| OPTLIB-0363 | [mem_conic_erase](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ConicCaratheodory.lean#L36) | lemma | `PointedCone.exists_minimal_linearIndependent` |
| OPTLIB-0364 | [conic_Caratheodory](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ConicCaratheodory.lean#L103) | theorem | `PointedCone.exists_minimal_linearIndependent` |
## Optlib/Convex/ConvexFunction.lean

| ID | 原声明 | 类型 | 当前数学接口 / 组合资源 |
| --- | --- | --- | --- |
| OPTLIB-0365 | [point_proportion](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ConvexFunction.lean#L45) | lemma | `AffineMap.left_vsub_lineMap` |
| OPTLIB-0366 | [Convex_first_order_condition](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ConvexFunction.lean#L58) | theorem | `ConvexOn.firstOrder_of_hasFDerivAt` |
| OPTLIB-0367 | [Convex_first_order_condition_inverse](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ConvexFunction.lean#L144) | theorem | `convexOn_of_forall_linear_support` |
| OPTLIB-0368 | [Convex_first_order_condition_iff](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ConvexFunction.lean#L189) | theorem | `convexOn_iff_forall_fderiv_support` |
| OPTLIB-0369 | [Convex_monotone_gradient](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ConvexFunction.lean#L194) | theorem | `convexOn_iff_monotone_fderiv` |
| OPTLIB-0370 | [Convex_first_order_condition'](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ConvexFunction.lean#L219) | theorem | `ConvexOn.firstOrder_of_hasFDerivAt` |
| OPTLIB-0371 | [Convex_first_order_condition_inverse'](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ConvexFunction.lean#L225) | theorem | `convexOn_of_forall_linear_support` |
| OPTLIB-0372 | [Convex_first_order_condition_iff'](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ConvexFunction.lean#L233) | theorem | `convexOn_iff_forall_fderiv_support` |
| OPTLIB-0373 | [Convex_monotone_gradient'](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ConvexFunction.lean#L238) | theorem | `convexOn_iff_monotone_fderiv` |
| OPTLIB-0374 | [monotone_gradient_convex'](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ConvexFunction.lean#L250) | theorem | `convexOn_iff_monotone_fderiv` |
| OPTLIB-0375 | [monotone_gradient_iff_convex'](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ConvexFunction.lean#L302) | theorem | `convexOn_iff_monotone_fderiv` |
| OPTLIB-0376 | [monotone_gradient_convex](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ConvexFunction.lean#L306) | theorem | `convexOn_iff_monotone_fderiv` |
| OPTLIB-0377 | [montone_gradient_iff_convex](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ConvexFunction.lean#L322) | theorem | `convexOn_iff_monotone_fderiv` |
| OPTLIB-0378 | [monotone_gradient_strict_convex](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ConvexFunction.lean#L340) | theorem | `strictConvexOn_iff_strictMono_fderiv` |
| OPTLIB-0379 | [strict_convex_monotone_gradient](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ConvexFunction.lean#L434) | theorem | `strictConvexOn_iff_strictMono_fderiv` |
| OPTLIB-0380 | [strict_convex_iff_monotone_gradient](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ConvexFunction.lean#L486) | theorem | `strictConvexOn_iff_strictMono_fderiv` |
## Optlib/Convex/Farkas.lean

| ID | 原声明 | 类型 | 当前数学接口 / 组合资源 |
| --- | --- | --- | --- |
| OPTLIB-0381 | [polyhedra_iff_cone](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/Farkas.lean#L44) | lemma | `Submodule.mem_span_range_iff_exists_fun`<br>`Submodule.mem_span_image_finset_iff_exists_fun'` |
| OPTLIB-0382 | [leq_tendsto_zero](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/Farkas.lean#L73) | lemma | `le_of_tendsto`<br>`Filter.Tendsto.const_div_atTop` |
| OPTLIB-0383 | [geq_tendsto_zero](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/Farkas.lean#L82) | lemma | `le_of_tendsto`<br>`Filter.Tendsto.const_div_atTop` |
| OPTLIB-0384 | [decompose_pn](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/Farkas.lean#L90) | lemma | `posPart_sub_negPart`<br>`posPart_nonneg`<br>`negPart_nonneg` |
| OPTLIB-0385 | [shift_sum](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/Farkas.lean#L101) | lemma | `Finset.sum_image`<br>`Finset.sum_coe_sort`<br>`Nat.add_right_cancel` |
| OPTLIB-0386 | [shift_not_in](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/Farkas.lean#L111) | lemma | `lt_irrefl` |
| OPTLIB-0387 | [mem_lt_m](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/Farkas.lean#L114) | lemma | `Finset.le_max'`<br>`Nat.lt_succ_of_le` |
| OPTLIB-0388 | [exist_of_mem_shift](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/Farkas.lean#L119) | lemma | `Finset.mem_image` |
| OPTLIB-0389 | [s_inter_t1_empty](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/Farkas.lean#L123) | lemma | `Finset.disjoint_iff_inter_eq_empty`<br>`Finset.disjoint_left`<br>`Finset.mem_image`<br>`Finset.le_max'`<br>`Nat.lt_succ_of_le` |
| OPTLIB-0390 | [s_inter_t2_empty](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/Farkas.lean#L134) | lemma | `Finset.disjoint_iff_inter_eq_empty`<br>`Finset.disjoint_left`<br>`Finset.mem_image`<br>`Finset.le_max'`<br>`Nat.lt_succ_of_le` |
| OPTLIB-0391 | [t1_inter_t2_empty](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/Farkas.lean#L146) | lemma | `Finset.disjoint_iff_inter_eq_empty`<br>`Finset.disjoint_left`<br>`Finset.mem_image`<br>`Finset.le_max'`<br>`Nat.lt_succ_of_le` |
| OPTLIB-0392 | [general_polyhedra_is_polyhedra_empty](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/Farkas.lean#L160) | lemma | `farkas_lemma_mixed`<br>`Submodule.fg_span`<br>`Submodule.FG.sup`<br>`PointedCone.isClosed_hull_finset_image` |
| OPTLIB-0393 | [general_polyhedra_is_polyhedra_ne](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/Farkas.lean#L172) | lemma | `farkas_lemma_mixed`<br>`Submodule.fg_span`<br>`Submodule.FG.sup`<br>`PointedCone.isClosed_hull_finset_image` |
| OPTLIB-0394 | [general_polyhedra_is_polyhedra](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/Farkas.lean#L286) | lemma | `farkas_lemma_mixed`<br>`Submodule.fg_span`<br>`Submodule.FG.sup`<br>`PointedCone.isClosed_hull_finset_image` |
| OPTLIB-0395 | [general_polyhedra_is_closed](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/Farkas.lean#L295) | lemma | `farkas_lemma_mixed`<br>`Submodule.fg_span`<br>`Submodule.FG.sup`<br>`PointedCone.isClosed_hull_finset_image` |
| OPTLIB-0396 | [Farkas](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/Farkas.lean#L301) | theorem | `farkas_lemma_mixed`<br>`InnerProductSpace.toDual` |
## Optlib/Convex/FiniteDimensionalConvexFunctionsLocallyLipschitz.lean

| ID | 原声明 | 类型 | 当前数学接口 / 组合资源 |
| --- | --- | --- | --- |
| OPTLIB-0397 | [Bounded_of_UpperBounded](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/FiniteDimensionalConvexFunctionsLocallyLipschitz.lean#L71) | lemma | `ConvexOn.isBounded_image_ball_of_bddAbove` |
| OPTLIB-0398 | [Lipschitz_of_Bounded](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/FiniteDimensionalConvexFunctionsLocallyLipschitz.lean#L130) | lemma | `ConvexOn.exists_lipschitzOnWith_of_isBounded` |
| OPTLIB-0399 | [Lipschitz_of_UpperBounded](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/FiniteDimensionalConvexFunctionsLocallyLipschitz.lean#L265) | theorem | `ConvexOn.isBounded_image_ball_of_bddAbove`<br>`ConvexOn.exists_lipschitzOnWith_of_isBounded` |
| OPTLIB-0400 | [LocallyLipschitzOn_of_UpperBounded](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/FiniteDimensionalConvexFunctionsLocallyLipschitz.lean#L275) | theorem | `ConvexOn.continuousOn_tfae`<br>`BddAbove.isBoundedUnder` |
| OPTLIB-0401 | [LocallyUpperBounded](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/FiniteDimensionalConvexFunctionsLocallyLipschitz.lean#L314) | lemma | `ConvexOn.continuousOn`<br>`IsCompact.bddAbove_image` |
| OPTLIB-0402 | [LocallyLipschitz_of_LocallyUpperBounded](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/FiniteDimensionalConvexFunctionsLocallyLipschitz.lean#L438) | lemma | `ConvexOn.continuousOn_tfae`<br>`BddAbove.isBoundedUnder` |
| OPTLIB-0403 | [FiniteDimensionalConvexFunctionsLocallyLipschitz](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/FiniteDimensionalConvexFunctionsLocallyLipschitz.lean#L488) | theorem | `ConvexOn.locallyLipschitzOn` |
| OPTLIB-0404 | [FiniteDimensionalConvexFunctionsContinous](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/FiniteDimensionalConvexFunctionsLocallyLipschitz.lean#L498) | theorem | `ConvexOn.continuousOn` |
## Optlib/Convex/ImageSubgradientClosed.lean

| ID | 原声明 | 类型 | 当前数学接口 / 组合资源 |
| --- | --- | --- | --- |
| OPTLIB-0405 | [real_liminf](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L13) | structure | `OptlibRecovery.ImageLiminf.real_liminf` |
| OPTLIB-0406 | [sub_self](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L23) | lemma | `Set.mem_image_of_mem` |
| OPTLIB-0407 | [f_sub](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L27) | lemma | `Set.image_subset_range` |
| OPTLIB-0408 | [f_BddBelow](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L32) | lemma | `BddBelow.mono` |
| OPTLIB-0409 | [infle_of_le](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L36) | lemma | `csInf_le_of_le` |
| OPTLIB-0410 | [BddAbove_inf_BddAbove](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L43) | lemma | `BddAbove.range_mono`<br>`csInf_le` |
| OPTLIB-0411 | [bounded_liminf](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L57) | def | `OptlibRecovery.ImageLiminf.bounded_liminf` |
| OPTLIB-0412 | [real_liminf.α](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L63) | def | `OptlibRecovery.ImageLiminf.real_liminf.α` |
| OPTLIB-0413 | [A_sub](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L70) | lemma | `Set.image_subset_range` |
| OPTLIB-0414 | [A_BddBelow](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L75) | lemma | `BddBelow.mono` |
| OPTLIB-0415 | [A_nonempty](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L79) | lemma | `Set.image_nonempty`<br>`Set.nonempty_Ici` |
| OPTLIB-0416 | [A_setisMono](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L82) | lemma | `Set.image_mono`<br>`Set.Ici_subset_Ici` |
| OPTLIB-0417 | [α_isMono](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L88) | lemma | `csInf_le_csInf` |
| OPTLIB-0418 | [A_converge](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L92) | lemma | `tendsto_atTop_ciSup` |
| OPTLIB-0419 | [lim_inf](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L97) | def | `OptlibRecovery.ImageLiminf.lim_inf` |
| OPTLIB-0420 | [lim_inf_def](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L100) | lemma | `Classical.choose_spec`<br>`tendsto_atTop_ciSup` |
| OPTLIB-0421 | [liminf_sup](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L104) | lemma | `Classical.choose_spec` |
| OPTLIB-0422 | [liminf_ge](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L110) | lemma | `le_ciSup` |
| OPTLIB-0423 | [succ_ge_zero](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L120) | lemma | `one_div_pos`<br>`Nat.cast_pos`<br>`Nat.succ_pos` |
| OPTLIB-0424 | [α_Ioc](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L125) | lemma | `tendsto_order`<br>`eventually_atTop`<br>`le_ciSup` |
| OPTLIB-0425 | [x_Ioo](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L141) | lemma | `Real.sInf_le_iff`<br>`csInf_le` |
| OPTLIB-0426 | [nat_converge_zero](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L155) | lemma | `tendsto_one_div_add_atTop_nhds_zero_nat` |
| OPTLIB-0427 | [α_left_converge](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L161) | lemma | `Filter.Tendsto.const_sub`<br>`tendsto_one_div_add_atTop_nhds_zero_nat` |
| OPTLIB-0428 | [α_right_converge](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L165) | lemma | `Filter.Tendsto.const_add`<br>`tendsto_one_div_add_atTop_nhds_zero_nat` |
| OPTLIB-0429 | [α_subseq_converge](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L169) | lemma | `tendsto_of_tendsto_of_tendsto_of_le_of_le`<br>`tendsto_add_atTop_iff_nat` |
| OPTLIB-0430 | [Aφ_n](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L184) | lemma | `MapClusterPt.liminf` |
| OPTLIB-0431 | [Aφ](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L200) | def | `OptlibRecovery.ImageLiminf.Aφ` |
| OPTLIB-0432 | [Aφ_sub](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L207) | lemma | `Classical.choose_spec` |
| OPTLIB-0433 | [Aφ_mono](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L214) | lemma | `strictMono_nat_of_lt_succ`<br>`Classical.choose_spec` |
| OPTLIB-0434 | [seq_tendsto_of_liminf](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L221) | lemma | `Filter.subseq_tendsto_of_neBot` |
| OPTLIB-0435 | [α_inequ''](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L233) | lemma | `csInf_le` |
| OPTLIB-0436 | [α_inequ'](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L239) | lemma | `csInf_le_of_le` |
| OPTLIB-0437 | [α_inequ](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L243) | lemma | `ciInf_mono` |
| OPTLIB-0438 | [ge_of_liminf](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L256) | lemma | `Filter.liminf_le_liminf` |
| OPTLIB-0439 | [add_BddBelow](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L267) | lemma | `BddBelow.range_add` |
| OPTLIB-0440 | [add_BddAbove'](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L269) | lemma | `BddAbove.range_add` |
| OPTLIB-0441 | [add_real_liminf](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L272) | def | `OptlibRecovery.ImageLiminf.add_real_liminf` |
| OPTLIB-0442 | [add_eq_add](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L275) | lemma | `Eq.refl` |
| OPTLIB-0443 | [sinf_le_mem](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L279) | lemma | `csInf_le` |
| OPTLIB-0444 | [add_le_sinf](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L285) | lemma | `le_csInf`<br>`add_le_add` |
| OPTLIB-0445 | [inf_ge_add](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L298) | lemma | `le_csInf`<br>`add_le_add` |
| OPTLIB-0446 | [tendsto_add](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L304) | lemma | `Filter.Tendsto.add` |
| OPTLIB-0447 | [add_liminf_ge_liminf_add](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L309) | lemma | `le_liminf_add` |
| OPTLIB-0448 | [point_eventually](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L325) | lemma | `Filter.Tendsto.eventually` |
| OPTLIB-0449 | [point_tendsto](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L336) | lemma | `Filter.Tendsto.eventually`<br>`Filter.Eventually.mono` |
| OPTLIB-0450 | [f_IsBoundedUnder](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L344) | lemma | `isBoundedUnder_of_eventually_ge`<br>`LowerSemicontinuous` |
| OPTLIB-0451 | [comp_real_liminf](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L353) | def | `OptlibRecovery.ImageLiminf.comp_real_liminf` |
| OPTLIB-0452 | [comp_point_tendsto_eq](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L356) | lemma | `Eq.refl` |
| OPTLIB-0453 | [comp_point_tendsto](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L359) | lemma | `Filter.Tendsto.comp`<br>`StrictMono.tendsto_atTop`<br>`Filter.Tendsto.eventually` |
| OPTLIB-0454 | [le_liminf_of_lowerSemicontinuous](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L366) | lemma | `Filter.le_liminf_iff` |
| OPTLIB-0455 | [f_converge_BddBelow](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L390) | lemma | `Filter.Tendsto.bddBelow_range` |
| OPTLIB-0456 | [f_converge_BddAbove](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L393) | lemma | `Filter.Tendsto.bddAbove_range` |
| OPTLIB-0457 | [tendsto_real_liminf](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L396) | def | `OptlibRecovery.ImageLiminf.tendsto_real_liminf` |
| OPTLIB-0458 | [liminf_eq](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L402) | lemma | `Filter.Tendsto.liminf_eq` |
| OPTLIB-0459 | [fx](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L419) | def | `OptlibRecovery.ImageLiminf.fx` |
| OPTLIB-0460 | [tendsto_cosnt_real_liminf](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L421) | lemma | `tendsto_const_nhds` |
| OPTLIB-0461 | [const_real_liminf](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L424) | def | `OptlibRecovery.ImageLiminf.const_real_liminf` |
| OPTLIB-0462 | [liminf_const_eq](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L427) | lemma | `Filter.liminf_const` |
| OPTLIB-0463 | [inequ₁](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L443) | lemma | `is_subgradient_at_coe_iff`<br>`mem_innerProductSubdifferentialAt_iff` |
| OPTLIB-0464 | [inequ₃2'](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L446) | lemma | `Filter.Tendsto.inner`<br>`Filter.Tendsto.const_sub` |
| OPTLIB-0465 | [fx_BddAbove_tendsto](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L452) | lemma | `Filter.Tendsto.const_sub` |
| OPTLIB-0466 | [fx_BddAbove'](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L457) | lemma | `Filter.Tendsto.bddAbove_range` |
| OPTLIB-0467 | [fx_BddAbove''](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L462) | lemma | `is_subgradient_at_coe_iff`<br>`le_sub_iff_add_le` |
| OPTLIB-0468 | [fx_BddAbove](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L469) | lemma | `BddAbove.range_mono`<br>`Filter.Tendsto.bddAbove_range`<br>`is_subgradient_at_coe_iff` |
| OPTLIB-0469 | [fx](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L477) | def | `OptlibRecovery.ImageGraph.fx` |
| OPTLIB-0470 | [gy](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L483) | def | `OptlibRecovery.ImageGraph.gy` |
| OPTLIB-0471 | [hax'](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L491) | lemma | `Eq.refl` |
| OPTLIB-0472 | [hax](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L493) | lemma | `BddAbove.range_mono`<br>`Filter.Tendsto.bddAbove_range`<br>`is_subgradient_at_coe_iff` |
| OPTLIB-0473 | [hag'](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L497) | lemma | `Eq.refl` |
| OPTLIB-0474 | [hag](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L499) | lemma | `Filter.Tendsto.inner`<br>`Filter.Tendsto.bddAbove_range` |
| OPTLIB-0475 | [inequ₂'](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L506) | lemma | `Filter.liminf_le_liminf` |
| OPTLIB-0476 | [inequ₂](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L512) | lemma | `Filter.liminf_le_liminf`<br>`Filter.liminf_const` |
| OPTLIB-0477 | [inequ₃1](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L518) | lemma | `Filter.le_liminf_iff`<br>`LowerSemicontinuous`<br>`isBoundedUnder_of_eventually_ge` |
| OPTLIB-0478 | [inequ₃2](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L521) | lemma | `Filter.Tendsto.liminf_eq` |
| OPTLIB-0479 | [inequ₃3](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L524) | lemma | `add_le_add`<br>`Filter.le_liminf_iff`<br>`Filter.Tendsto.liminf_eq` |
| OPTLIB-0480 | [inequ₃3'](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L529) | lemma | `Eq.ge`<br>`Filter.Tendsto.liminf_eq` |
| OPTLIB-0481 | [inequ₃'''](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L532) | lemma | `le_liminf_add` |
| OPTLIB-0482 | [inequ₃](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L536) | lemma | `le_trans`<br>`le_liminf_add`<br>`Filter.le_liminf_iff`<br>`Filter.Tendsto.liminf_eq` |
| OPTLIB-0483 | [inequ₄](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L542) | lemma | `isClosed_graph_subdifferentialWithinAt`<br>`IsClosed.mem_of_tendsto`<br>`is_subgradient_at_coe_iff` |
| OPTLIB-0484 | [Image_subgradient_closed](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L549) | theorem | `isClosed_graph_subdifferentialWithinAt`<br>`IsClosed.mem_of_tendsto` |
## Optlib/Convex/QuasiConvexFirstOrder.lean

| ID | 原声明 | 类型 | 当前数学接口 / 组合资源 |
| --- | --- | --- | --- |
| OPTLIB-0485 | [Quasiconvex_first_order_condition_right](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/QuasiConvexFirstOrder.lean#L19) | theorem | `IsLocalMaxOn.hasFDerivWithinAt_nonpos` |
## Optlib/Convex/StronglyConvex.lean

| ID | 原声明 | 类型 | 当前数学接口 / 组合资源 |
| --- | --- | --- | --- |
| OPTLIB-0486 | [Strongly_Convex_Bound](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/StronglyConvex.lean#L22) | theorem | `StrongConvexOn` |
| OPTLIB-0487 | [stronglyConvexOn_def](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/StronglyConvex.lean#L35) | theorem | `StrongConvexOn` |
| OPTLIB-0488 | [Strongly_Convex_Unique_Minima](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/StronglyConvex.lean#L49) | theorem | `StrongConvexOn.strictConvexOn`<br>`StrictConvexOn.eq_of_isMinOn` |
| OPTLIB-0489 | [strongconvex_of_convex_add_sq](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/StronglyConvex.lean#L89) | lemma | `ConvexOn.strongConvexOn_add_quadratic` |
| OPTLIB-0490 | [Strong_Convex_lower](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/StronglyConvex.lean#L133) | theorem | `strongConvexOn_iff_monotone_fderiv` |
| OPTLIB-0491 | [Lower_Strong_Convex](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/StronglyConvex.lean#L144) | theorem | `strongConvexOn_iff_monotone_fderiv` |
| OPTLIB-0492 | [Strong_Convex_iff_lower](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/StronglyConvex.lean#L157) | theorem | `strongConvexOn_iff_monotone_fderiv` |
| OPTLIB-0493 | [Strong_Convex_second_lower](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/StronglyConvex.lean#L161) | theorem | `StrongConvexOn.firstOrder_of_hasFDerivAt` |
## Optlib/Convex/Subgradient.lean

| ID | 原声明 | 类型 | 当前数学接口 / 组合资源 |
| --- | --- | --- | --- |
| OPTLIB-0494 | [HasSubgradientAt](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/Subgradient.lean#L56) | def | `innerProductSubdifferentialAt` |
| OPTLIB-0495 | [HasSubgradientWithinAt](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/Subgradient.lean#L59) | def | `innerProductSubdifferentialWithinAt` |
| OPTLIB-0496 | [SubderivAt](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/Subgradient.lean#L63) | def | `innerProductSubdifferentialAt` |
| OPTLIB-0497 | [SubderivWithinAt](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/Subgradient.lean#L66) | def | `innerProductSubdifferentialWithinAt` |
| OPTLIB-0498 | [mem_SubderivAt](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/Subgradient.lean#L70) | theorem | `innerProductSubdifferentialAt` |
| OPTLIB-0499 | [hasSubgradientWithinAt_univ](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/Subgradient.lean#L73) | theorem | `innerProductSubdifferentialWithinAt_univ` |
| OPTLIB-0500 | [HasSubgradientAt.hasSubgradientWithinAt](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/Subgradient.lean#L77) | theorem | `subdifferentialWithinAt_antitone` |
| OPTLIB-0501 | [SubderivAt_SubderivWithinAt](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/Subgradient.lean#L80) | theorem | `innerProductSubdifferentialWithinAt_univ` |
| OPTLIB-0502 | [HasSubgradientAt_HasBanachSubgradientAt](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/Subgradient.lean#L93) | theorem | `mem_innerProductSubdifferentialAt_iff` |
| OPTLIB-0503 | [HasBanachSubgradientAt_HasSubgradientAt](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/Subgradient.lean#L105) | theorem | `mem_innerProductSubdifferentialAt_iff` |
| OPTLIB-0504 | [HasSubgradientWithinAt_HasBanachSubgradientWithinAt](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/Subgradient.lean#L117) | theorem | `mem_innerProductSubdifferentialWithinAt_iff` |
| OPTLIB-0505 | [HasBanachSubgradientWithinAt_HasSubgradientWithinAt](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/Subgradient.lean#L129) | theorem | `mem_innerProductSubdifferentialWithinAt_iff` |
| OPTLIB-0506 | [SubderivAt.congr](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/Subgradient.lean#L148) | theorem | `subdifferentialWithinAt_congr` |
| OPTLIB-0507 | [SubderivWithinAt.congr](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/Subgradient.lean#L151) | theorem | `subdifferentialWithinAt_congr` |
| OPTLIB-0508 | [SubderivWithinAt.congr_of_mem](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/Subgradient.lean#L157) | theorem | `subdifferentialWithinAt_congr` |
| OPTLIB-0509 | [SubderivAt.congr_mono](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/Subgradient.lean#L160) | theorem | `subdifferentialWithinAt_congr` |
| OPTLIB-0510 | [SubderivAt.isClosed](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/Subgradient.lean#L165) | theorem | `isClosed_subdifferential` |
| OPTLIB-0511 | [SubderivWithinAt.isClosed](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/Subgradient.lean#L174) | theorem | `isClosed_subdifferentialWithinAt` |
| OPTLIB-0512 | [SubderivAt.convex](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/Subgradient.lean#L184) | theorem | `convex_strongDualSubdifferential` |
| OPTLIB-0513 | [SubderivWithinAt.convex](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/Subgradient.lean#L203) | theorem | `convex_subdifferentialWithinAt` |
| OPTLIB-0514 | [subgradientAt_mono](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/Subgradient.lean#L223) | theorem | `subdifferentialWithinAt_monotone` |
| OPTLIB-0515 | [SubderivWithinAt.Nonempty](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/Subgradient.lean#L244) | theorem | `ConvexOn.innerProductSubdifferentialWithinAt_nonempty` |
| OPTLIB-0516 | [SubderivAt.nonempty](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/Subgradient.lean#L255) | theorem | `ConvexOn.innerProductSubdifferentialWithinAt_nonempty` |
| OPTLIB-0517 | [SubderivWithinAt_eq_gradient](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/Subgradient.lean#L279) | theorem | `subdifferentialWithinAt_eq_singleton` |
| OPTLIB-0518 | [SubderivWithinAt_eq_FDeriv](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/Subgradient.lean#L360) | theorem | `subdifferentialWithinAt_eq_singleton` |
| OPTLIB-0519 | [SubderivAt_eq_gradient](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/Subgradient.lean#L369) | theorem | `subdifferentialWithinAt_eq_singleton` |
| OPTLIB-0520 | [HasSubgradientAt_zero_of_isMinOn](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/Subgradient.lean#L382) | theorem | `zero_mem_subdifferentialWithinAt_iff` |
| OPTLIB-0521 | [isMinOn_of_HasSubgradentAt_zero](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/Subgradient.lean#L385) | theorem | `zero_mem_subdifferentialWithinAt_iff` |
| OPTLIB-0522 | [HasSubgradientAt_zero_iff_isMinOn](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/Subgradient.lean#L390) | theorem | `zero_mem_subdifferentialWithinAt_iff` |
| OPTLIB-0523 | [HasSubgradientWithinAt_zero_of_isMinOn](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/Subgradient.lean#L394) | theorem | `zero_mem_subdifferentialWithinAt_iff` |
| OPTLIB-0524 | [isMinOn_of_HasSubgradentWithinAt_zero](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/Subgradient.lean#L398) | theorem | `zero_mem_subdifferentialWithinAt_iff` |
| OPTLIB-0525 | [HasSubgradientWithinAt_zero_iff_isMinOn](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/Subgradient.lean#L403) | theorem | `zero_mem_subdifferentialWithinAt_iff` |
| OPTLIB-0526 | [SubderivAt_zero](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/Subgradient.lean#L407) | lemma | `innerProductSubdifferentialAt` |
| OPTLIB-0527 | [first_order_convex_iff_subgradient](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/Subgradient.lean#L409) | theorem | `zero_mem_subdifferentialWithinAt_iff` |
| OPTLIB-0528 | [HasSubgradientAt.pos_smul](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/Subgradient.lean#L432) | theorem | `subdifferentialWithinAt_pos_smul` |
| OPTLIB-0529 | [SubderivAt.pos_smul](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/Subgradient.lean#L440) | theorem | `subdifferentialWithinAt_pos_smul` |
| OPTLIB-0530 | [SubderivAt.add_subset](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/Subgradient.lean#L466) | theorem | `sum_subdifferential_subset_subdifferential_add` |
| OPTLIB-0531 | [leq_tendsto_zero](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/Subgradient.lean#L475) | lemma | `le_of_forall_pos_lt_add` |
| OPTLIB-0532 | [SubderivAt.add](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/Subgradient.lean#L488) | theorem | `subdifferentialAt_add_eq_of_continuousAt` |
| OPTLIB-0533 | [SubderivAt_of_norm_at_zero](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/Subgradient.lean#L644) | theorem | `strongDualSubdifferential_norm_zero_eq_closedBall` |
| OPTLIB-0534 | [SubderivAt_abs](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/Subgradient.lean#L661) | theorem | `innerProductSubdifferentialAt_abs` |
## Optlib/Differential/Calculation.lean

| ID | 原声明 | 类型 | 当前数学接口 / 组合资源 |
| --- | --- | --- | --- |
| OPTLIB-0535 | [HasGradientAtFilter.comp](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L47) | theorem | `HasGradientAtFilter.comp` |
| OPTLIB-0536 | [HasGradientWithinAt.comp](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L55) | theorem | `HasGradientWithinAt.comp` |
| OPTLIB-0537 | [HasGradientAt.comp_hasGradientWithinAt](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L60) | theorem | `HasGradientAt.comp_hasGradientWithinAt` |
| OPTLIB-0538 | [HasGradientWithinAt.comp_of_mem](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L65) | theorem | `HasGradientAtFilter.comp` |
| OPTLIB-0539 | [HasGradientAt.comp](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L71) | theorem | `HasGradientAt.comp` |
| OPTLIB-0540 | [gradient.comp](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L75) | theorem | `gradient_comp` |
| OPTLIB-0541 | [HasGradientAtFilter.const_smul](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L85) | theorem | `HasGradientAtFilter.const_smul` |
| OPTLIB-0542 | [HasGradientWithinAt.const_smul](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L92) | theorem | `HasGradientWithinAt.const_smul` |
| OPTLIB-0543 | [HasGradientAt.const_smul](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L96) | theorem | `HasGradientAt.const_smul` |
| OPTLIB-0544 | [gradient_const_smul](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L100) | theorem | `gradient_const_smul` |
| OPTLIB-0545 | [HasGradientAtFilter.const_smul'](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L106) | theorem | `HasGradientAtFilter.const_smul` |
| OPTLIB-0546 | [HasGradientWithinAt.const_smul'](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L109) | theorem | `HasGradientWithinAt.const_smul` |
| OPTLIB-0547 | [HasGradientAt.const_smul'](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L113) | theorem | `HasGradientAt.const_smul` |
| OPTLIB-0548 | [gradient_const_smul'](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L117) | theorem | `gradient_const_smul` |
| OPTLIB-0549 | [HasGradientAtFilter.add](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L128) | theorem | `HasGradientAtFilter.add` |
| OPTLIB-0550 | [HasGradientWithinAt.add](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L135) | theorem | `HasGradientWithinAt.add` |
| OPTLIB-0551 | [HasGradientAt.add](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L140) | theorem | `HasGradientAt.add` |
| OPTLIB-0552 | [gradient_add](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L144) | theorem | `gradient_add` |
| OPTLIB-0553 | [HasGradientAtFilter.add_const](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L148) | theorem | `HasGradientAtFilter.add_const` |
| OPTLIB-0554 | [HasGradientWithinAt.add_const](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L152) | theorem | `HasGradientWithinAt.add_const` |
| OPTLIB-0555 | [HasGradientAt.add_const](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L156) | theorem | `HasGradientAt.add_const` |
| OPTLIB-0556 | [gradient_add_const](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L160) | theorem | `gradient_add_const` |
| OPTLIB-0557 | [HasGradientAtFilter.const_add](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L165) | theorem | `HasGradientAtFilter.const_add` |
| OPTLIB-0558 | [HasGradientWithinAt.const_add](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L169) | theorem | `HasGradientWithinAt.const_add` |
| OPTLIB-0559 | [HasGradientAt.const_add](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L173) | theorem | `HasGradientAt.const_add` |
| OPTLIB-0560 | [Gradient_const_add](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L177) | theorem | `gradient_const_add` |
| OPTLIB-0561 | [HasGradientAtFilter.sum](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L191) | theorem | `HasGradientAtFilter.sum` |
| OPTLIB-0562 | [HasGradientWithinAt.sum](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L198) | theorem | `HasGradientWithinAt.sum` |
| OPTLIB-0563 | [HasGradientAt.sum](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L202) | theorem | `HasGradientAt.sum` |
| OPTLIB-0564 | [gradient_sum](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L206) | theorem | `gradient_sum` |
| OPTLIB-0565 | [HasGradientAtFilter.neg](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L216) | theorem | `HasGradientAtFilter.neg` |
| OPTLIB-0566 | [HasGradientWithinAt.neg](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L222) | theorem | `HasGradientWithinAt.neg` |
| OPTLIB-0567 | [HasGradientAt.neg](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L226) | theorem | `HasGradientAt.neg` |
| OPTLIB-0568 | [gradient_neg](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L230) | theorem | `gradient_neg` |
| OPTLIB-0569 | [HasGradientAtFilter.sub](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L243) | theorem | `HasGradientAtFilter.sub` |
| OPTLIB-0570 | [HasGradientWithinAt.sub](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L248) | theorem | `HasGradientWithinAt.sub` |
| OPTLIB-0571 | [HasGradientAt.sub](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L253) | theorem | `HasGradientAt.sub` |
| OPTLIB-0572 | [gradient_sub](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L257) | theorem | `gradient_sub` |
| OPTLIB-0573 | [HasGradientAtFilter.sub_const](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L261) | theorem | `HasGradientAtFilter.sub_const` |
| OPTLIB-0574 | [HasGradientWithinAt.sub_const](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L265) | theorem | `HasGradientWithinAt.sub_const` |
| OPTLIB-0575 | [HasGradientAt.sub_const](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L269) | theorem | `HasGradientAt.sub_const` |
| OPTLIB-0576 | [Gradient_sub_const](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L273) | theorem | `gradient_sub_const` |
| OPTLIB-0577 | [HasGradientAtFilter.const_sub](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L276) | theorem | `HasGradientAtFilter.const_sub` |
| OPTLIB-0578 | [HasGradientWithinAt.const_sub](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L280) | theorem | `HasGradientWithinAt.const_sub` |
| OPTLIB-0579 | [HasGradientAt.const_sub](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L284) | theorem | `HasGradientAt.const_sub` |
| OPTLIB-0580 | [gradient_const_sub](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L288) | theorem | `gradient_const_sub` |
| OPTLIB-0581 | [equiv_lemma_mul](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L301) | lemma | `map_add`<br>`SemilinearMapClass.map_smul_inv` |
| OPTLIB-0582 | [HasGradientAt.mul](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L306) | theorem | `HasGradientAt.mul` |
| OPTLIB-0583 | [HasGradientWithinAt.mul](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L313) | theorem | `HasGradientWithinAt.mul` |
| OPTLIB-0584 | [gradient_mul](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L321) | theorem | `gradient_fun_mul` |
| OPTLIB-0585 | [HasGradientAt.mul'](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L328) | theorem | `HasGradientAt.mul` |
| OPTLIB-0586 | [HasGradientWithinAt.mul'](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L332) | theorem | `HasGradientWithinAt.mul` |
| OPTLIB-0587 | [gradient_mul'](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L337) | theorem | `gradient_mul` |
| OPTLIB-0588 | [equiv_lemma_mul_const](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L347) | lemma | `SemilinearMapClass.map_smul_inv` |
| OPTLIB-0589 | [HasGradientWithinAt.mul_const](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L350) | theorem | `HasGradientWithinAt.mul_const` |
| OPTLIB-0590 | [HasGradientAt.mul_const](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L356) | theorem | `HasGradientAt.mul_const` |
| OPTLIB-0591 | [gradient_mul_const](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L362) | theorem | `gradient_mul_const` |
| OPTLIB-0592 | [equiv_lemma_const_mul](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L366) | lemma | `SemilinearMapClass.map_smul_inv` |
| OPTLIB-0593 | [HasGradientWithinAt.const_mul](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L369) | theorem | `HasGradientWithinAt.const_mul` |
| OPTLIB-0594 | [HasGradientAt.const_mul](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L375) | theorem | `HasGradientAt.const_mul` |
| OPTLIB-0595 | [gradient_const_mul](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L381) | theorem | `gradient_const_mul` |
| OPTLIB-0596 | [HasGradientWithinAt.mul_const'](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L387) | theorem | `HasGradientWithinAt.mul_const` |
| OPTLIB-0597 | [HasGradientAt.mul_const'](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L391) | theorem | `HasGradientAt.mul_const` |
| OPTLIB-0598 | [gradient_mul_const'](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L395) | theorem | `gradient_mul_const` |
| OPTLIB-0599 | [HasGradientWithinAt.const_mul'](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L399) | theorem | `HasGradientWithinAt.const_mul` |
| OPTLIB-0600 | [HasGradientAt.const_mul'](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L403) | theorem | `HasGradientAt.const_mul` |
| OPTLIB-0601 | [gradient_const_mul'](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L407) | theorem | `gradient_const_mul` |
## Optlib/Differential/GradientDiv.lean

| ID | 原声明 | 类型 | 当前数学接口 / 组合资源 |
| --- | --- | --- | --- |
| OPTLIB-0602 | [Vert_abs](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/GradientDiv.lean#L33) | lemma | `abs_abs_sub_abs_le_abs_sub` |
| OPTLIB-0603 | [Vert_div](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/GradientDiv.lean#L37) | lemma | `norm_div`<br>`norm_inv` |
| OPTLIB-0604 | [Simplifying₁](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/GradientDiv.lean#L41) | lemma | `one_div_le_one_div_of_le`<br>`norm_div`<br>`norm_mul` |
| OPTLIB-0605 | [Simplifying₂](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/GradientDiv.lean#L62) | lemma | `div_mul_cancel₀`<br>`norm_div`<br>`norm_mul` |
| OPTLIB-0606 | [div_div_mul](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/GradientDiv.lean#L80) | lemma | `one_div_le_one_div_of_le`<br>`norm_div`<br>`norm_mul` |
| OPTLIB-0607 | [HasGradientAt.one_div](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/GradientDiv.lean#L88) | theorem | `hasDerivAt_inv`<br>`HasDerivAt.comp_hasFDerivAt`<br>`hasGradientAt_iff_hasFDerivAt` |
## Optlib/Differential/Lemmas.lean

| ID | 原声明 | 类型 | 当前数学接口 / 组合资源 |
| --- | --- | --- | --- |
| OPTLIB-0608 | [bounded_lowersemicontinuous_to_epi_closed](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Lemmas.lean#L34) | lemma | `LowerSemicontinuous.isClosed_epigraph` |
| OPTLIB-0609 | [ContinuousAt_Convergence](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Lemmas.lean#L100) | theorem | `Metric.continuousAt_iff_forall_closedBall` |
| OPTLIB-0610 | [Convergence_ContinuousAt](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Lemmas.lean#L117) | theorem | `Metric.continuousAt_iff_forall_closedBall` |
| OPTLIB-0611 | [ContinuousAt_iff_Convergence](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Lemmas.lean#L140) | theorem | `Metric.continuousAt_iff_forall_closedBall` |
| OPTLIB-0612 | [continuous](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Lemmas.lean#L146) | lemma | `Metric.continuousAt_iff` |
| OPTLIB-0613 | [continuous_positive_neighborhood](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Lemmas.lean#L153) | lemma | `Filter.Tendsto.eventually_const_lt`<br>`Metric.nhds_basis_closedBall` |
| OPTLIB-0614 | [continuous_positive_direction](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Lemmas.lean#L162) | lemma | `Filter.Tendsto.eventually_const_lt`<br>`Metric.nhds_basis_closedBall` |
| OPTLIB-0615 | [deriv_function_comp_segment](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Lemmas.lean#L188) | theorem | `HasFDerivAt.comp_hasDerivAt` |
| OPTLIB-0616 | [HasFDeriv_Convergence](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Lemmas.lean#L207) | theorem | `hasFDerivAt_iff_forall_norm_sub_le` |
| OPTLIB-0617 | [Convergence_HasFDeriv](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Lemmas.lean#L229) | theorem | `hasFDerivAt_iff_forall_norm_sub_le` |
| OPTLIB-0618 | [HasFDeriv_iff_Convergence_Point](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Lemmas.lean#L248) | theorem | `hasFDerivAt_iff_forall_norm_sub_le` |
| OPTLIB-0619 | [HasFDeriv_iff_Convergence](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Lemmas.lean#L257) | theorem | `hasFDerivAt_iff_forall_norm_sub_le` |
| OPTLIB-0620 | [HasGradient_Convergence](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Lemmas.lean#L274) | theorem | `hasGradientAt_iff_forall_norm_sub_le` |
| OPTLIB-0621 | [Convergence_HasGradient](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Lemmas.lean#L283) | theorem | `hasGradientAt_iff_forall_norm_sub_le` |
| OPTLIB-0622 | [HasGradient_iff_Convergence_Point](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Lemmas.lean#L289) | theorem | `hasGradientAt_iff_forall_norm_sub_le` |
| OPTLIB-0623 | [HasGradient_iff_Convergence](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Lemmas.lean#L297) | theorem | `hasGradientAt_iff_forall_norm_sub_le` |
| OPTLIB-0624 | [gradient_norm_sq_eq_two_self](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Lemmas.lean#L304) | lemma | `hasGradientAt_const_mul_norm_sub_sq` |
| OPTLIB-0625 | [gradient_of_inner_const](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Lemmas.lean#L323) | lemma | `ContinuousLinearMap.hasFDerivAt` |
| OPTLIB-0626 | [gradient_of_const_mul_norm](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Lemmas.lean#L334) | lemma | `hasGradientAt_const_mul_norm_sub_sq` |
| OPTLIB-0627 | [gradient_of_sq](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Lemmas.lean#L343) | lemma | `hasGradientAt_const_mul_norm_sub_sq` |
| OPTLIB-0628 | [sub_normsquare_gradient](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Lemmas.lean#L377) | lemma | `HasGradientAt.sub`<br>`hasGradientAt_const_mul_norm_sub_sq` |
| OPTLIB-0629 | [gradient_continuous_of_contdiffat](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Lemmas.lean#L391) | lemma | `ContDiffAt.continuousAt_gradient` |
| OPTLIB-0630 | [gradient_continuous_of_contdiffon](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Lemmas.lean#L408) | lemma | `ContDiffAt.continuousAt_gradient` |
| OPTLIB-0631 | [expansion](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Lemmas.lean#L433) | lemma | `exists_hasGradientAt_eq_sub_on_segment` |
| OPTLIB-0632 | [general_expansion](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Lemmas.lean#L467) | lemma | `exists_hasGradientAt_eq_sub_on_segment` |
| OPTLIB-0633 | [lagrange](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Lemmas.lean#L502) | theorem | `exists_hasGradientAt_eq_sub_on_segment` |
| OPTLIB-0634 | [fst_norm_le_prod_L2](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Lemmas.lean#L549) | lemma | `WithLp.norm_fst_le` |
| OPTLIB-0635 | [snd_norm_le_prod_L2](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Lemmas.lean#L554) | lemma | `WithLp.norm_snd_le` |
| OPTLIB-0636 | [prod_norm_le_block_sum_L2](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Lemmas.lean#L559) | lemma | `norm_add_le`<br>`WithLp.norm_toLp_fst`<br>`WithLp.norm_toLp_snd` |
| OPTLIB-0637 | [norm_prod_right_zero](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Lemmas.lean#L566) | lemma | `WithLp.norm_toLp_fst` |
| OPTLIB-0638 | [norm_prod_left_zero](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Lemmas.lean#L570) | lemma | `WithLp.norm_toLp_snd` |
| OPTLIB-0639 | [instNormedSpaceProdL2](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Lemmas.lean#L583) | instance | `WithLp.instProdNormedSpace` |
| OPTLIB-0640 | [instIsBoundedLinearMapL2equiv](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Lemmas.lean#L592) | instance | `ContinuousLinearMap.isBoundedLinearMap` |
## Optlib/Differential/Subdifferential.lean

| ID | 原声明 | 类型 | 当前数学接口 / 组合资源 |
| --- | --- | --- | --- |
| OPTLIB-0641 | [differential_fun](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Subdifferential.lean#L21) | def | `OptlibRecovery.Frechet.differential_fun` |
| OPTLIB-0642 | [f_subdifferential](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Subdifferential.lean#L25) | def | `frechetSubdifferentialAt`<br>`innerProductFrechetSubdifferentialAt` |
| OPTLIB-0643 | [subdifferential](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Subdifferential.lean#L29) | def | `innerProductLimitingSubdifferentialAt` |
| OPTLIB-0644 | [active_domain](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Subdifferential.lean#L34) | def | `OptlibRecovery.Frechet.active_domain` |
| OPTLIB-0645 | [critial_point](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Subdifferential.lean#L38) | def | `OptlibRecovery.Frechet.critial_point` |
| OPTLIB-0646 | [has_f_subdiff_iff](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Subdifferential.lean#L42) | theorem | `mem_innerProductFrechetSubdifferentialAt_iff`<br>`Filter.le_liminf_iff`<br>`EReal.exists_between_coe_real`<br>`eventually_nhdsWithin_iff` |
| OPTLIB-0647 | [subdifferential_subset](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Subdifferential.lean#L129) | theorem | `innerProductFrechetSubdifferentialAt_subset_limiting` |
| OPTLIB-0648 | [convex_f_f_subdiff_eq_subgradient](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Subdifferential.lean#L134) | theorem | `ConvexOn.frechetSubdifferentialAt_eq_subdifferentialAt` |
| OPTLIB-0649 | [f_subdiff_neg_f_subdiff_unique](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Subdifferential.lean#L326) | theorem | `eq_neg_of_mem_frechetSubdifferentialAt_neg` |
| OPTLIB-0650 | [f_subdiff_add](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Subdifferential.lean#L356) | theorem | `add_mem_frechetSubdifferentialAt` |
| OPTLIB-0651 | [f_subdiff_smul](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Subdifferential.lean#L367) | theorem | `smul_mem_frechetSubdifferentialAt` |
| OPTLIB-0652 | [first_order_optimality_condition](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Subdifferential.lean#L379) | theorem | `IsLocalMin.zero_mem_frechetSubdifferentialAt` |
| OPTLIB-0653 | [first_order_optimality_condition'](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Subdifferential.lean#L389) | theorem | `IsLocalMin.zero_mem_frechetSubdifferentialAt`<br>`innerProductFrechetSubdifferentialAt_subset_limiting` |
| OPTLIB-0654 | [HasGradientAt_iff_f_subdiff](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Subdifferential.lean#L405) | theorem | `hasFDerivAt_iff_mem_frechetSubdifferentialAt` |
| OPTLIB-0655 | [f_subdiff_gradiant](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Subdifferential.lean#L428) | theorem | `HasFDerivAt.frechetSubdifferentialAt_eq_singleton` |
| OPTLIB-0656 | [subdiff_gradient](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Subdifferential.lean#L438) | theorem | `innerProductLimitingSubdifferentialAt_eq_singleton` |
| OPTLIB-0657 | [f_subdiff_add_smooth](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Subdifferential.lean#L476) | theorem | `HasFDerivAt.mem_frechetSubdifferentialAt_add_iff` |
| OPTLIB-0658 | [f_subdiff_prox](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Subdifferential.lean#L480) | lemma | `sub_mem_innerProductFrechetSubdifferentialAt_of_mem_prox` |
| OPTLIB-0659 | [f_subdiff_add'](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Subdifferential.lean#L495) | theorem | `HasFDerivAt.mem_frechetSubdifferentialAt_add_iff`<br>`hasFDerivAt_iff_mem_frechetSubdifferentialAt`<br>`add_mem_frechetSubdifferentialAt` |
| OPTLIB-0660 | [subdiff_add](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Subdifferential.lean#L532) | theorem | `mem_innerProductLimitingSubdifferentialAt_add_iff`<br>`innerProductLimitingSubdifferentialAt_eq_singleton` |
| OPTLIB-0661 | [f_subdiff_smul_prox](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Subdifferential.lean#L686) | lemma | `sub_mem_innerProductFrechetSubdifferentialAt_of_mem_prox`<br>`smul_mem_frechetSubdifferentialAt` |
| OPTLIB-0662 | [rela_proximal_operator_partial](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Subdifferential.lean#L690) | theorem | `sub_mem_innerProductFrechetSubdifferentialAt_of_mem_prox`<br>`innerProductFrechetSubdifferentialAt_subset_limiting` |
## Optlib/Function/KL.lean

| ID | 原声明 | 类型 | 当前数学接口 / 组合资源 |
| --- | --- | --- | --- |
| OPTLIB-0663 | [limsubdifferential_Graph](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/KL.lean#L16) | def | `OptlibRecovery.KL.limsubdifferential_Graph` |
| OPTLIB-0664 | [subdifferential_Graph](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/KL.lean#L19) | def | `OptlibRecovery.KL.subdifferential_Graph` |
| OPTLIB-0665 | [subdifferential_Graph'](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/KL.lean#L22) | lemma | `mem_innerProductLimitingSubdifferentialAt_iff_mem_closure` |
| OPTLIB-0666 | [GraphOfSubgradientIsClosed](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/KL.lean#L55) | theorem | `mem_innerProductLimitingSubdifferentialAt_iff_mem_closure`<br>`isClosed_closure` |
| OPTLIB-0667 | [desingularizing_function](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/KL.lean#L74) | def | `IsKLDesingularizer` |
| OPTLIB-0668 | [desingularizing_function_is_nonneg](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/KL.lean#L78) | lemma | `IsKLDesingularizer.pos` |
| OPTLIB-0669 | [KL_point_with_reparameter](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/KL.lean#L119) | def | `OptlibRecovery.KL.KL_point_with_reparameter` |
| OPTLIB-0670 | [KL_point](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/KL.lean#L125) | def | `HasKLAt` |
| OPTLIB-0671 | [KL_function](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/KL.lean#L131) | def | `OptlibRecovery.KL.KL_function` |
| OPTLIB-0672 | [KL_property_with_regularization](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/KL.lean#L139) | def | `OptlibRecovery.KL.KL_property_with_regularization` |
| OPTLIB-0673 | [deriv_of_const_mul_func](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/KL.lean#L145) | lemma | `deriv_const_mul_id` |
| OPTLIB-0674 | [const_mul_special_concave](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/KL.lean#L152) | lemma | `IsKLDesingularizer.linear` |
| OPTLIB-0675 | [one_div_type_trans](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/KL.lean#L176) | lemma | `ENNReal.ofReal_div_of_pos`<br>`ENNReal.ofReal_add` |
| OPTLIB-0676 | [const_mul_edist_ge_one](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/KL.lean#L190) | lemma | `ENNReal.ofReal_mul`<br>`mul_le_mul'`<br>`inv_mul_cancel₀` |
| OPTLIB-0677 | [edist_geq_const](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/KL.lean#L202) | lemma | `exists_pos_le_infEDist_innerProductLimitingSubdifferentialAt` |
| OPTLIB-0678 | [KL_property_at_noncritical_point](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/KL.lean#L263) | theorem | `hasKLAt_of_not_mem_innerProductLimitingSubdifferentialAt` |
| OPTLIB-0679 | [real_geq_ennreal_ofreal_geq](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/KL.lean#L284) | lemma | `ENNReal.ofReal_le_ofReal`<br>`mul_le_mul'` |
| OPTLIB-0680 | [is_constant_on](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/KL.lean#L309) | def | `OptlibRecovery.KL.is_constant_on` |
| OPTLIB-0681 | [exist_constant_value](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/KL.lean#L313) | lemma | `Set.exists_eq_singleton_iff_nonempty_subsingleton` |
| OPTLIB-0682 | [uniformized_KL_property](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/KL.lean#L323) | theorem | `IsCompact.exists_uniform_kl_inequality`<br>`Metric.mem_thickening_iff_infDist_lt` |
## Optlib/Function/L1Space.lean

| ID | 原声明 | 类型 | 当前数学接口 / 组合资源 |
| --- | --- | --- | --- |
| OPTLIB-0683 | [l₁](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/L1Space.lean#L44) | def | `OptlibRecovery.L1.l₁` |
| OPTLIB-0684 | [f](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/L1Space.lean#L54) | def | `OptlibRecovery.L1.f` |
| OPTLIB-0685 | [σ](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/L1Space.lean#L57) | def | `OptlibRecovery.L1.σ` |
| OPTLIB-0686 | [continuous_map_sigma](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/L1Space.lean#L59) | theorem | `ContinuousLinearMap.continuous` |
| OPTLIB-0687 | [sigma_orthogonal_same_index](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/L1Space.lean#L61) | theorem | `Module.Basis.constrL_basis` |
| OPTLIB-0688 | [sigma_orthogonal_diff_index](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/L1Space.lean#L64) | theorem | `Module.Basis.constrL_basis` |
| OPTLIB-0689 | [sigma_apply_basis](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/L1Space.lean#L67) | theorem | `Module.Basis.constrL_basis` |
| OPTLIB-0690 | [sigma_norm_apply](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/L1Space.lean#L72) | theorem | `Module.Basis.constrL_basis`<br>`Fintype.sum_ite_eq'` |
| OPTLIB-0691 | [sigma_decompose_apply](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/L1Space.lean#L88) | theorem | `Module.Basis.constrL_apply`<br>`Module.Basis.constrL_basis` |
| OPTLIB-0692 | [l1_norm_eq](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/L1Space.lean#L110) | theorem | `PiLp.norm_eq_of_L1`<br>`Module.Basis.constrL_apply`<br>`Module.Basis.constrL_basis`<br>`Fintype.sum_ite_eq'`<br>`norm_mul` |
| OPTLIB-0693 | [l1Ball_sub_convexHull](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/L1Space.lean#L129) | theorem | `sum_mem_convexHull_range_union_neg_of_sum_abs_le_one` |
| OPTLIB-0694 | [sigma_is_injective](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/L1Space.lean#L270) | theorem | `Module.Basis.injective_constr_of_linearIndependent`<br>`PiLp.linearIndependent_single_of_ne_zero`<br>`Module.Basis.ne_zero` |
## Optlib/Function/Lsmooth.lean

| ID | 原声明 | 类型 | 当前数学接口 / 组合资源 |
| --- | --- | --- | --- |
| OPTLIB-0695 | [lipschitz_continuous_upper_bound](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/Lsmooth.lean#L49) | theorem | `is_l_smooth_on.upper_bound` |
| OPTLIB-0696 | [lower_to_lipschitz](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/Lsmooth.lean#L109) | theorem | `lipschitzOnWith_of_inv_mul_norm_sub_sq_le_inner` |
| OPTLIB-0697 | [lipschitz_continuos_upper_bound'](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/Lsmooth.lean#L146) | theorem | `is_l_smooth_on.upper_bound` |
| OPTLIB-0698 | [lipschitz_minima_lower_bound](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/Lsmooth.lean#L170) | theorem | `inv_two_mul_norm_sq_le_sub_of_quadratic_upper_model` |
| OPTLIB-0699 | [lipschitz_to_lnorm_sub_convex](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/Lsmooth.lean#L200) | theorem | `convexOn_quadratic_sub_iff_fderiv_upper_model` |
| OPTLIB-0700 | [convex_to_lower](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/Lsmooth.lean#L241) | theorem | `convexOn_quadratic_sub_iff_gradient_cocoercive` |
| OPTLIB-0701 | [lipschitz_to_lower](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/Lsmooth.lean#L403) | theorem | `is_l_smooth_on_univ_iff_gradient_cocoercive` |
| OPTLIB-0702 | [lower_iff_lipschitz](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/Lsmooth.lean#L410) | theorem | `is_l_smooth_on_univ_iff_gradient_cocoercive` |
| OPTLIB-0703 | [lipshictz_iff_lnorm_sub_convex](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/Lsmooth.lean#L415) | theorem | `convexOn_quadratic_sub_iff_gradient_cocoercive`<br>`is_l_smooth_on_univ_iff_gradient_cocoercive` |
| OPTLIB-0704 | [lower_iff_lnorm_sub_convex](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/Lsmooth.lean#L425) | theorem | `convexOn_quadratic_sub_iff_gradient_cocoercive` |
## Optlib/Function/MinimaClosedFunction.lean

| ID | 原声明 | 类型 | 当前数学接口 / 组合资源 |
| --- | --- | --- | --- |
| OPTLIB-0705 | [l0](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/MinimaClosedFunction.lean#L23) | lemma | `sInf_le_sInf_of_isCoinitialFor`<br>`sInf_le_sInf` |
| OPTLIB-0706 | [IsMinOn.of_isCompact_preimage](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/MinimaClosedFunction.lean#L68) | theorem | `LowerSemicontinuous.nonempty_isCompact_isMinOn_of_isCompact_sublevel` |
| OPTLIB-0707 | [IsCompact_isMinOn_of_isCompact_preimage](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/MinimaClosedFunction.lean#L94) | theorem | `LowerSemicontinuous.nonempty_isCompact_isMinOn_of_isCompact_sublevel` |
| OPTLIB-0708 | [strong_quasi](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/MinimaClosedFunction.lean#L119) | def | `StrictQuasiconvexOn` |
| OPTLIB-0709 | [isMinOn_unique](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/MinimaClosedFunction.lean#L124) | theorem | `StrictQuasiconvexOn.eq_of_isMinOn` |
## Optlib/Function/Proximal.lean

| ID | 原声明 | 类型 | 当前数学接口 / 组合资源 |
| --- | --- | --- | --- |
| OPTLIB-0710 | [prox_prop](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/Proximal.lean#L28) | def | `prox` |
| OPTLIB-0711 | [prox_set](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/Proximal.lean#L34) | def | `prox` |
| OPTLIB-0712 | [prox_point](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/Proximal.lean#L39) | def | `OptlibRecovery.ProxFinal.prox_point` |
| OPTLIB-0713 | [prox_set_compact_of_lowersemi](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/Proximal.lean#L46) | theorem | `prox_toEReal_nonempty_isCompact_of_lowerSemicontinuous_bddBelow` |
| OPTLIB-0714 | [prox_set_compact_of_convex](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/Proximal.lean#L166) | theorem | `prox_eq_singleton_of_proper_closed_convex`<br>`isCompact_singleton` |
| OPTLIB-0715 | [prox_well_define](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/Proximal.lean#L307) | theorem | `prox_toEReal_nonempty_isCompact_of_lowerSemicontinuous_bddBelow` |
| OPTLIB-0716 | [prox_well_define_convex](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/Proximal.lean#L313) | theorem | `prox_eq_singleton_of_proper_closed_convex` |
| OPTLIB-0717 | [prox_point_c](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/Proximal.lean#L323) | def | `OptlibRecovery.ProxFinal.prox_point_c` |
| OPTLIB-0718 | [prox_point_c'](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/Proximal.lean#L329) | def | `OptlibRecovery.ProxFinal.prox_point_c'` |
| OPTLIB-0719 | [prox_unique_of_convex](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/Proximal.lean#L346) | theorem | `ConvexOn.strongConvexOn_add_quadratic`<br>`StrongConvexOn.strictConvexOn`<br>`StrictConvexOn.eq_of_isMinOn` |
| OPTLIB-0720 | [convex_of_norm_sq](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/Proximal.lean#L360) | lemma | `convexOn_dist`<br>`ConvexOn.pow`<br>`ConvexOn.smul` |
| OPTLIB-0721 | [Subderivat_eq_SubderivWithinAt_univ](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/Proximal.lean#L399) | lemma | `innerProductSubdifferentialWithinAt_univ` |
| OPTLIB-0722 | [proximal_shift](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/Proximal.lean#L414) | theorem | `proximal_mapping_scaling_translation` |
| OPTLIB-0723 | [proximal_scale](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/Proximal.lean#L446) | theorem | `proximal_mapping_scaling_translation` |
| OPTLIB-0724 | [proximal_add_linear](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/Proximal.lean#L491) | theorem | `proximal_mapping_quadratic_perturbation` |
| OPTLIB-0725 | [proximal_add_sq](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/Proximal.lean#L512) | theorem | `proximal_mapping_quadratic_perturbation`<br>`prox_add_const` |
| OPTLIB-0726 | [prox_iff_subderiv](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/Proximal.lean#L550) | theorem | `mem_prox_toEReal_iff_dual_subgradient` |
| OPTLIB-0727 | [prox_iff_grad](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/Proximal.lean#L585) | theorem | `mem_prox_toEReal_iff_fderiv_eq` |
| OPTLIB-0728 | [prox_iff_grad_smul](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/Proximal.lean#L604) | theorem | `mem_prox_toEReal_iff_fderiv_eq`<br>`ConvexOn.smul` |
| OPTLIB-0729 | [prox_iff_subderiv_smul](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/Proximal.lean#L628) | theorem | `mem_prox_toEReal_iff_dual_subgradient`<br>`subdifferentialWithinAt_pos_smul` |
## Optlib/Optimality/Constrained_Problem.lean

| ID | 原声明 | 类型 | 当前数学接口 / 组合资源 |
| --- | --- | --- | --- |
| OPTLIB-0730 | [Constrained_OptimizationProblem](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Constrained_Problem.lean#L49) | structure | `OptlibRecovery.Constrained.Constrained_OptimizationProblem` |
| OPTLIB-0731 | [FeasPoint](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Constrained_Problem.lean#L65) | def | `OptlibRecovery.Constrained.Constrained_OptimizationProblem.FeasPoint` |
| OPTLIB-0732 | [FeasSet](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Constrained_Problem.lean#L72) | def | `OptlibRecovery.Constrained.Constrained_OptimizationProblem.FeasSet` |
| OPTLIB-0733 | [Global_Minimum](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Constrained_Problem.lean#L78) | def | `OptlibRecovery.Constrained.Constrained_OptimizationProblem.Global_Minimum` |
| OPTLIB-0734 | [Global_Maximum](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Constrained_Problem.lean#L84) | def | `OptlibRecovery.Constrained.Constrained_OptimizationProblem.Global_Maximum` |
| OPTLIB-0735 | [Local_Minimum](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Constrained_Problem.lean#L91) | def | `OptlibRecovery.Constrained.Constrained_OptimizationProblem.Local_Minimum` |
| OPTLIB-0736 | [Local_Maximum](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Constrained_Problem.lean#L98) | def | `OptlibRecovery.Constrained.Constrained_OptimizationProblem.Local_Maximum` |
| OPTLIB-0737 | [Strict_Local_Minimum](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Constrained_Problem.lean#L105) | def | `OptlibRecovery.Constrained.Constrained_OptimizationProblem.Strict_Local_Minimum` |
| OPTLIB-0738 | [active_set](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Constrained_Problem.lean#L113) | def | `OptlibRecovery.Constrained.Constrained_OptimizationProblem.active_set` |
| OPTLIB-0739 | [equality_constraint_active_set](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Constrained_Problem.lean#L117) | lemma | `Finset.subset_union_left` |
| OPTLIB-0740 | [linearized_feasible_directions](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Constrained_Problem.lean#L123) | def | `OptlibRecovery.Constrained.Constrained_OptimizationProblem.linearized_feasible_directions` |
| OPTLIB-0741 | [LICQ](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Constrained_Problem.lean#L132) | def | `OptlibRecovery.Constrained.Constrained_OptimizationProblem.LICQ` |
| OPTLIB-0742 | [Lagrange_function](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Constrained_Problem.lean#L139) | def | `OptlibRecovery.Constrained.Constrained_OptimizationProblem.Lagrange_function` |
| OPTLIB-0743 | [IsLinear](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Constrained_Problem.lean#L148) | def | `OptlibRecovery.Constrained.Constrained_OptimizationProblem.IsLinear` |
| OPTLIB-0744 | [IsLinear_iff](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Constrained_Problem.lean#L150) | lemma | `Iff.rfl` |
| OPTLIB-0745 | [IsLinear_iff'](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Constrained_Problem.lean#L152) | lemma | `real_inner_comm` |
| OPTLIB-0746 | [LinearCQ](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Constrained_Problem.lean#L161) | def | `OptlibRecovery.Constrained.Constrained_OptimizationProblem.LinearCQ` |
| OPTLIB-0747 | [linearized_feasible_directions_convex](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Constrained_Problem.lean#L180) | theorem | `PointedCone.convex` |
| OPTLIB-0748 | [posTangentCone_localmin_inner_pos](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Constrained_Problem.lean#L199) | lemma | `IsLocalMinOn.hasFDerivWithinAt_nonneg` |
| OPTLIB-0749 | [linearized_feasible_directions_contain_tagent_cone](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Constrained_Problem.lean#L391) | theorem | `IsLocalMinOn.hasFDerivWithinAt_nonneg`<br>`IsLocalMaxOn.hasFDerivWithinAt_nonpos` |
| OPTLIB-0750 | [local_Minimum_TangentCone](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Constrained_Problem.lean#L462) | theorem | `IsLocalMinOn.hasFDerivWithinAt_nonneg` |
| OPTLIB-0751 | [local_Minimum_TangentCone'](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Constrained_Problem.lean#L467) | theorem | `IsLocalMinOn.hasFDerivWithinAt_nonneg` |
| OPTLIB-0752 | [contdiff_equiv](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Constrained_Problem.lean#L476) | lemma | `ContDiffAt.continuousAt_gradient` |
| OPTLIB-0753 | [diffable_of_hasgradient_nhds](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Constrained_Problem.lean#L493) | lemma | `ContDiffAt.differentiableAt_one` |
| OPTLIB-0754 | [LICQ_inactive_nhds](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Constrained_Problem.lean#L504) | lemma | `ContinuousAt.eventually_lt` |
| OPTLIB-0755 | [contdiff_hasgradientat](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Constrained_Problem.lean#L537) | lemma | `ContDiffAt.eventually` |
| OPTLIB-0756 | [LICQ_nhds_grad](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Constrained_Problem.lean#L544) | lemma | `Filter.eventually_all_finset` |
| OPTLIB-0757 | [StrictFderivAt_of_FderivAt_of_ContinuousAt](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Constrained_Problem.lean#L561) | lemma | `ContDiffAt.hasStrictFDerivAt'` |
| OPTLIB-0758 | [inactive_constraint_one](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Constrained_Problem.lean#L588) | theorem | `Filter.Tendsto.eventually_const_lt` |
| OPTLIB-0759 | [exist_forall_forall_exist](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Constrained_Problem.lean#L597) | lemma | `Filter.eventually_all_finset` |
| OPTLIB-0760 | [inactive_constraint](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Constrained_Problem.lean#L621) | theorem | `Filter.Tendsto.eventually_const_lt` |
| OPTLIB-0761 | [LICQ_mlen](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Constrained_Problem.lean#L646) | lemma | `LinearIndependent.fintype_card_le_finrank` |
| OPTLIB-0762 | [LICQ_Axfullrank](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Constrained_Problem.lean#L651) | lemma | `LinearIndependent.rank_matrix` |
| OPTLIB-0763 | [LICQ_existZ](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Constrained_Problem.lean#L662) | lemma | `LinearMap.finrank_range_add_finrank_ker`<br>`Module.finBasis`<br>`LinearIndependent.rank_matrix`<br>`Matrix.rank_transpose` |
| OPTLIB-0764 | [mulVec_eq_toEuclidean](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Constrained_Problem.lean#L713) | lemma | `Matrix.ofLp_toLpLin` |
| OPTLIB-0765 | [inj_iff_full_finrank](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Constrained_Problem.lean#L717) | lemma | `LinearMap.ker_eq_bot_iff_range_eq_top_of_finrank_eq_finrank` |
| OPTLIB-0766 | [inj_transpose_iff_inj_of_sq](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Constrained_Problem.lean#L727) | lemma | `LinearMap.ker_eq_bot_iff_range_eq_top_of_finrank_eq_finrank` |
| OPTLIB-0767 | [LICQ_injM](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Constrained_Problem.lean#L732) | lemma | `LinearMap.ker_eq_bot_iff_range_eq_top_of_finrank_eq_finrank`<br>`Matrix.rank_self_mul_transpose`<br>`Matrix.rank_transpose_mul_self`<br>`Matrix.rank_transpose` |
| OPTLIB-0768 | [LICQ_strictfderiv_Ax_elem](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Constrained_Problem.lean#L778) | lemma | `ContDiffAt.hasStrictFDerivAt` |
| OPTLIB-0769 | [LICQ_implicit_f](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Constrained_Problem.lean#L829) | lemma | `HasStrictFDerivAt.map_implicitFunction_eq`<br>`HasStrictFDerivAt.tendsto_implicitFunction` |
| OPTLIB-0770 | [eq_lemma](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Constrained_Problem.lean#L865) | lemma | `norm_smul`<br>`smul_smul`<br>`smul_sub` |
| OPTLIB-0771 | [comap1](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Constrained_Problem.lean#L873) | lemma | `AntilipschitzWith.comap_nhds_le`<br>`ContinuousLinearMap.bijective_iff_dense_range_and_antilipschitz`<br>`comap_norm_nhds_zero` |
| OPTLIB-0772 | [comap2](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Constrained_Problem.lean#L899) | lemma | `tendsto_of_norm_sub_div_norm_tendsto_zero` |
| OPTLIB-0773 | [LICQ_tendsto](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Constrained_Problem.lean#L934) | lemma | `AntilipschitzWith.tendsto_of_dist_div_norm_tendsto_zero` |
| OPTLIB-0774 | [LICQ_linearized_feasible_directions_sub_posTangentCone](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Constrained_Problem.lean#L996) | theorem | `HasStrictFDerivAt.exists_curve_lift`<br>`HasDerivAt.mem_posTangentConeAt`<br>`exists_feasible_curve_of_linearIndependent` |
| OPTLIB-0775 | [LICQ_linearized_feasible_directions_eq_posTangentCone](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Constrained_Problem.lean#L1140) | theorem | `exists_feasible_curve_of_linearIndependent` |
| OPTLIB-0776 | [local_Minimum_constraint_qualification_descent_direction'](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Constrained_Problem.lean#L1154) | theorem | `IsLocalMinOn.hasFDerivWithinAt_nonneg` |
| OPTLIB-0777 | [local_Minimum_constraint_qualification_descent_direction''](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Constrained_Problem.lean#L1162) | theorem | `IsLocalMinOn.hasFDerivWithinAt_nonneg` |
| OPTLIB-0778 | [subtype_sum](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Constrained_Problem.lean#L1173) | lemma | `Fintype.sum_of_injective` |
| OPTLIB-0779 | [first_order_neccessary_general](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Constrained_Problem.lean#L1201) | theorem | `IsLocalMinOn.exists_lagrange_multipliers_of_constraint_qualification` |
| OPTLIB-0780 | [first_order_neccessary_LICQ](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Constrained_Problem.lean#L1277) | theorem | `IsLocalMinOn.exists_lagrange_multipliers_of_constraint_qualification`<br>`exists_feasible_curve_of_linearIndependent` |
| OPTLIB-0781 | [LinearCQ_linear_constraint_eq](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Constrained_Problem.lean#L1299) | theorem | `real_inner_comm` |
| OPTLIB-0782 | [LinearCQ_linear_constraint_gradient_eq](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Constrained_Problem.lean#L1306) | theorem | `HasGradientAt.add_const`<br>`ContinuousLinearMap.hasFDerivAt` |
| OPTLIB-0783 | [LinearCQ_linear_constraint_ineq](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Constrained_Problem.lean#L1315) | theorem | `real_inner_comm` |
| OPTLIB-0784 | [LinearCQ_linear_constraint_gradient_ineq](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Constrained_Problem.lean#L1322) | theorem | `HasGradientAt.add_const`<br>`ContinuousLinearMap.hasFDerivAt` |
| OPTLIB-0785 | [Linear_linearized_feasible_directions_eq_posTangentCone](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Constrained_Problem.lean#L1331) | theorem | `exists_pos_forall_mem_feasible_ray` |
| OPTLIB-0786 | [first_order_neccessary_LinearCQ](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Constrained_Problem.lean#L1399) | theorem | `IsLocalMinOn.exists_lagrange_multipliers_of_constraint_qualification` |
## Optlib/Optimality/OptimalityConditionOfUnconstrainedProblem.lean

| ID | 原声明 | 类型 | 当前数学接口 / 组合资源 |
| --- | --- | --- | --- |
| OPTLIB-0787 | [DescentDirection](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/OptimalityConditionOfUnconstrainedProblem.lean#L20) | def | `OptlibRecovery.Optimality.DescentDirection` |
| OPTLIB-0788 | [optimal_no_descent_direction](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/OptimalityConditionOfUnconstrainedProblem.lean#L27) | theorem | `IsLocalMin.hasFDerivAt_eq_zero`<br>`InnerProductSpace.toDual` |
| OPTLIB-0789 | [first_order_unconstrained](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/OptimalityConditionOfUnconstrainedProblem.lean#L99) | theorem | `IsLocalMin.hasFDerivAt_eq_zero`<br>`InnerProductSpace.toDual` |
| OPTLIB-0790 | [first_order_convex](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/OptimalityConditionOfUnconstrainedProblem.lean#L112) | theorem | `ConvexOn.isMinOn_univ_iff_fderiv_eq_zero`<br>`HasFDerivAt.fderiv` |
| OPTLIB-0791 | [first_order_convex_iff](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/OptimalityConditionOfUnconstrainedProblem.lean#L127) | theorem | `ConvexOn.isMinOn_univ_iff_fderiv_eq_zero`<br>`HasFDerivAt.fderiv` |
## Optlib/Optimality/Weak_Duality.lean

| ID | 原声明 | 类型 | 当前数学接口 / 组合资源 |
| --- | --- | --- | --- |
| OPTLIB-0792 | [dual_objective](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Weak_Duality.lean#L20) | def | `OptlibRecovery.Constrained.Constrained_OptimizationProblem.dual_objective` |
| OPTLIB-0793 | [dual_problem](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Weak_Duality.lean#L24) | def | `OptlibRecovery.Constrained.Constrained_OptimizationProblem.dual_problem` |
| OPTLIB-0794 | [inf_value](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Weak_Duality.lean#L31) | def | `OptlibRecovery.Constrained.Constrained_OptimizationProblem.inf_value` |
| OPTLIB-0795 | [sup_value](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Weak_Duality.lean#L33) | def | `OptlibRecovery.Constrained.Constrained_OptimizationProblem.sup_value` |
| OPTLIB-0796 | [KKT_point](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Weak_Duality.lean#L37) | def | `OptlibRecovery.Constrained.Constrained_OptimizationProblem.KKT_point` |
| OPTLIB-0797 | [empty_domain_inf_value_top](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Weak_Duality.lean#L52) | lemma | `sInf_empty`<br>`Set.image_empty` |
| OPTLIB-0798 | [empty_FeasSet_inf_value_top](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Weak_Duality.lean#L58) | lemma | `sInf_empty`<br>`Set.image_empty` |
| OPTLIB-0799 | [objective_le_sup](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Weak_Duality.lean#L62) | lemma | `le_sSup` |
| OPTLIB-0800 | [dual_objective_le_top_nonempty](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Weak_Duality.lean#L68) | lemma | `iInf_lt_top`<br>`EReal.coe_lt_top` |
| OPTLIB-0801 | [dual_objective_eq_top_empty](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Weak_Duality.lean#L76) | lemma | `iInf_of_empty` |
| OPTLIB-0802 | [objective_infimum_global_minimum](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Weak_Duality.lean#L84) | lemma | `sInf_le`<br>`EReal.coe_le_coe_iff` |
| OPTLIB-0803 | [global_minimum_objective_infimum](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Weak_Duality.lean#L98) | lemma | `IsMinOn.iInf_eq`<br>`IsMinOn.comp_mono`<br>`EReal.coe_strictMono` |
| OPTLIB-0804 | [objective_maximum_global_maximum](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Weak_Duality.lean#L116) | lemma | `le_sSup`<br>`EReal.coe_le_coe_iff` |
| OPTLIB-0805 | [weak_duality](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Weak_Duality.lean#L130) | theorem | `lagrangian_dual_objective_le_sInf_of_penalty_nonpos` |
| OPTLIB-0806 | [weak_duality_aux](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Weak_Duality.lean#L153) | theorem | `lagrangian_dual_objective_le_sInf_of_penalty_nonpos`<br>`EReal.coe_toReal`<br>`sSup_le` |
| OPTLIB-0807 | [weak_duality'](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Weak_Duality.lean#L172) | theorem | `lagrangian_dual_objective_le_sInf_of_penalty_nonpos`<br>`EReal.coe_toReal`<br>`sInf_empty`<br>`sSup_le` |
| OPTLIB-0808 | [ConcaveOn.sum](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Weak_Duality.lean#L188) | lemma | `ConcaveOn.finset_sum` |
| OPTLIB-0809 | [convex_problem_convex_Lagrange](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Weak_Duality.lean#L202) | theorem | `ConvexOn.sub`<br>`ConcaveOn.smul`<br>`ConcaveOn.finset_sum` |
| OPTLIB-0810 | [diff_problem_diff_Lagrange](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Weak_Duality.lean#L221) | theorem | `DifferentiableAt.sub`<br>`DifferentiableAt.fun_sum`<br>`DifferentiableAt.const_mul` |
| OPTLIB-0811 | [KKT_multipliers_objective_eq_Lagrangian](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Weak_Duality.lean#L236) | theorem | `Finset.sum_eq_zero`<br>`lagrangian_apply` |
| OPTLIB-0812 | [KKT_multipliers_inf_value_aux](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Weak_Duality.lean#L255) | theorem | `ConvexOn.isMinOn_univ_iff_fderiv_eq_zero`<br>`lagrangian_dual_objective_eq_of_isMinOn_of_penalty_eq_zero` |
| OPTLIB-0813 | [KKT_multipliers_inf_value](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Weak_Duality.lean#L284) | theorem | `ConvexOn.isMinOn_univ_iff_fderiv_eq_zero`<br>`lagrangian_dual_objective_eq_of_isMinOn_of_penalty_eq_zero`<br>`IsMinOn.iInf_eq`<br>`EReal.toReal_coe` |
| OPTLIB-0814 | [KKT_multipliers_dual_feasible](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Weak_Duality.lean#L301) | theorem | `lagrangian_dual_objective_eq_of_isMinOn_of_penalty_eq_zero`<br>`EReal.coe_ne_bot` |
| OPTLIB-0815 | [optimal_multipliers_solution_dual_problem](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Weak_Duality.lean#L319) | theorem | `isMaxOn_lagrangian_dual_objective_of_isMinOn` |
