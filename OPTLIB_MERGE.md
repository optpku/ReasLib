# Optlib → ReasLib 合库说明

本版本在原ReasLib基础上整合了[optsuite/optlib](https://github.com/optsuite/optlib/tree/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3)的数学内容，固定来源提交为 `5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3`。

- **完成范围**：815项原声明均已核对；695条原定理/引理均有经过验证的正式数学归宿，120项辅助声明分别复用、整合或记录处置。
- **整合方式**：按声明依赖复用mathlib/ReasLib接口，进行必要的拆分与抽象。内容直接属于ReasLib；编译不依赖独立Optlib库。原结论可由统一接口恢复，部分通过组合结果或正式内部证明保留，包括168项ADMM私有来源结论；不等于新增695个公共定理。
- **主要内容**：梯度与光滑性、凸与非凸次微分、近端与最优性条件，以及GD、次梯度、PG、加速方法、ADMM和BCD等算法理论。后续打磨还统一了共享估计、KL有限长度及几何收敛率接口。
- **验证与保留**：固定Lean4.30.0及mathlib版本，已完成来源恢复、编译及公理检查；原ReasLib数学内容完整保留。

[来源映射](docs/integration/optlib/source-map.json)和[接口指南](docs/subdifferential.md)随库保留。完整合库账本、恢复证书、运行日志及历史验收归档保存在本地开发档案中，不作为库的编译依赖或本版本文件的一部分。源文件署名和许可证保留于源码及 `LICENSES/`。

算法的实际终端结论、假设和未覆盖范围见[算法收敛说明](docs/algorithms.md)；来源覆盖不等于全部教材算法都已有通用收敛理论。
