# ReasLib

[English](README.md) | 简体中文

教材形式化能够得到机器检查的证明，但其中的声明往往依赖局部记号、具体假设和表示方式。ReasLib 从已有形式化成果中构建共同 Lean 定理库，形成可复用的数学接口，并保留它们与来源陈述及证明之间的联系。定理库也整合了 [Stacks Project 的 Lean 形式化](https://github.com/optpku/stacks)中的数学模块。

两个相关工具支撑这一方向：

| 工具 | 作用 |
|---|---|
| [M2F](https://github.com/imathwy/M2F) | 将数学文献形式化为 Lean 内容。 |
| [LIFT](https://github.com/wl-ma/LIFT) | 从形式化内容中构建可复用的 Lean 接口，将库整合与来源规格的恢复结合起来。 |

ReasLib 保存持续扩充的共同库；教材形式化输入包括 [ReasBook](https://github.com/optpku/ReasBook)，独立教材补全项目保存在 [ReasLibSources](https://github.com/wl-ma/ReasLibSources)。

[教材目录](#教材目录) · [公共模块](#公共模块) · [实验结果](#实验结果) · [来源与版本](#来源与版本) · [参与贡献](#参与贡献) · [许可证](#许可证)

| 当前库状态 | 记录 |
|---|---|
| 统一版本 | Lean **4.32.0**；固定 mathlib 提交 |
| 教材源码 | `Books/` 中的 **3 本教材** |
| 公共内容 | `ReasLib/` 中 **26,103 个 Lean 模块** |
| Stacks 来源对应 | `stacks_project/` 中 **20,813 个文件** |
| 定理库入口 | `import ReasLib` |

Stacks 整合内容包含**尚未完成的证明**。含 `sorry` 的模块即使编译通过，也不代表相关陈述已经得到证明；使用具体结果前请查看源码。文件数量是仓库模块数量，不代表已完成的定理数量或对原文的完整覆盖。

## 教材目录

可以对照浏览整合后的教材源码和固定版本的上游输入。库内副本包含后续修改，可能与最初输入不同。

| 教材 | 作者与版本 | 浏览 |
|---|---|---|
| Introduction to Real Analysis, Volume I | Jiri Lebl，2025 | [库内源码](Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025) · [上游来源](https://github.com/optpku/ReasBook/tree/f9674e6420188b5921fdbff7917aaf0e10cfa8a0/ReasBook/Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025) |
| First-Order Methods in Optimization | Amir Beck，2017 | [库内源码](Books/FirstOrderMethodsOptimization_Beck_2017) · [上游来源](https://github.com/optpku/ReasBook/tree/f9674e6420188b5921fdbff7917aaf0e10cfa8a0/ReasBook/Books/FirstOrderMethodsOptimization_Beck_2017) |
| Analysis II | Terence Tao，2022 | [库内源码](Books/Analysis2_Tao_2022) · [上游来源](https://github.com/optpku/ReasBook/tree/f9674e6420188b5921fdbff7917aaf0e10cfa8a0/ReasBook/Books/Analysis2_Tao_2022) |

## 公共模块

| 主题 | 内容与源码 |
|---|---|
| 微积分 | [混合导数交换](ReasLib/Analysis/Calculus/Clairaut.lean) · [迭代导数](ReasLib/Analysis/Calculus/IteratedDeriv.lean) · [区间分割与 Darboux 和](ReasLib/Analysis/OneVariable/Darboux.lean) |
| 凸分析 | [凸集](ReasLib/Analysis/Convex/Set.lean) · [线段](ReasLib/Analysis/Convex/Segment.lean) · [锥](ReasLib/Analysis/Convex/Cone.lean) · [相对内部与凸组合](ReasLib/Analysis/Convex/IntrinsicInterior.lean) · [Fenchel 共轭](ReasLib/Analysis/Convex/Conjugate.lean) |
| 优化 | [统一入口](ReasLib/Optimization.lean) · [问题模型](ReasLib/Optimization/Problems/) · [近端映射](ReasLib/Optimization/Proximal/) · [算法](ReasLib/Optimization/Algorithms/) · [应用](ReasLib/Optimization/Applications/) · [算法保证与导入说明](docs/algorithms.md) |
| 矩阵与二次函数 | [广义对角矩阵](ReasLib/LinearAlgebra/Matrix/Diag.lean) · [正定矩阵诱导内积](ReasLib/Analysis/Matrix/PosDef.lean) · [二次仿射函数](ReasLib/Analysis/Matrix/QuadraticAffine.lean) · [Spectahedron](ReasLib/Geometry/Convex/Matrix/Spectahedron.lean) |
| 度量与赋范空间 | [压缩映射](ReasLib/Analysis/MetricSpace/Contraction.lean) · [有限维 ℓp 范数](ReasLib/Analysis/Normed/Lp/PiLp.lean) · [半空间](ReasLib/Analysis/InnerProductSpace/Halfspace.lean) |
| 序与实数列 | [非负正交象限](ReasLib/Analysis/Order/NonnegativeOrthant.lean) · [正正交象限](ReasLib/Analysis/Order/PositiveOrthant.lean) · [上极限与下极限](ReasLib/Analysis/Order/LiminfLimsup.lean) · [中位数集合](ReasLib/Order/Median.lean) |
| 测度论 | [Lebesgue 测度](ReasLib/MeasureTheory/Lebesgue.lean) · [可测函数](ReasLib/MeasureTheory/MeasurableFunction.lean) |
| 拓扑 | [余可数拓扑](ReasLib/Topology/Cocountable.lean) |
| 代数与代数几何 | [代数](ReasLib/Algebra/) · [环论](ReasLib/RingTheory/) · [代数几何](ReasLib/AlgebraicGeometry/) · [范畴论](ReasLib/CategoryTheory/) |
| Stacks 来源条目 | [按章节组织的来源检查](stacks_project/) · [署名及来源条款](ATTRIBUTION.md) |

可通过统一入口导入定理库，也可按需导入单个模块以缩小依赖范围：

```lean
import ReasLib
-- 或：import ReasLib.Optimization
```

[ReasLibStacks.lean](ReasLibStacks.lean) 继续保留为兼容入口；[次微分指南](docs/subdifferential.md)介绍部分接口。`stacks_project/` 将库声明对应到 Stacks Project 条目并包含来源侧检查，与 `ReasLib/` 中的可复用模块分工不同。

## 实验结果

历史实验报告、原始日志和验收记录独立保存，不属于本定理库源码。应按当前版本及其验证范围理解库内容。

## 来源与版本

| 对象 | 固定版本或来源 |
|---|---|
| 教材形式化 | [ReasBook](https://github.com/optpku/ReasBook)，来源提交 [`f9674e6`](https://github.com/optpku/ReasBook/tree/f9674e6420188b5921fdbff7917aaf0e10cfa8a0) |
| 优化库整合 | [Optlib](https://github.com/optsuite/optlib/tree/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3)，见[整合说明](OPTLIB_MERGE.md) |
| Stacks 形式化 | [optpku/stacks](https://github.com/optpku/stacks)，来源提交 `15c3fe52db3ef9e5cbc00832ca517adb70910992` |
| Lean | [lean-toolchain](lean-toolchain)：`leanprover/lean4:v4.32.0` |
| mathlib | `81a5d257c8e410db227a6665ed08f64fea08e997`，固定于 [lakefile.lean](lakefile.lean) |

引入的形式化内容保留来源署名和适用声明。Stacks Project 原始文本的条款见 [ATTRIBUTION.md](ATTRIBUTION.md)；教材作者与形式化、整合贡献者分别记录。

## 参与贡献

1. 增加或修改结果前，确认数学来源并检查已有声明。
2. 保留来源署名，记录相关来源版本。
3. 使用固定工具链验证变更模块及受影响的使用方后提交。

## 许可证

ReasLib 代码采用 [Apache License 2.0](LICENSE)。引入内容保留其适用的署名和许可条款，详见 [NOTICE](NOTICE)、[ATTRIBUTION.md](ATTRIBUTION.md) 和 [LICENSES/](LICENSES/)。该许可适用于仓库材料，不授予原教材的版权使用权。
