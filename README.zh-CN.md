# ReasLib

[English](README.md) | 简体中文

本版本已整合Optlib，范围见[合库说明](OPTLIB_MERGE.md)。正式库使用见[次微分接口指南](docs/subdifferential.md)，来源追溯见[来源记录](docs/integration/optlib/README.md)。开发证据保存在本地归档；下方三书300项表格为历史批次范围。

教材形式化能够得到机器检查的证明，但其中的声明往往依赖局部记号、具体假设和表示方式。ReasLib 从这些已有成果中构建共同 Lean 定理库，形成可复用的数学接口，并保留它们与来源陈述及证明之间的对应关系。

两个相关工具支撑这一方向：

| 工具 | 作用 |
|---|---|
| [M2F](https://github.com/imathwy/M2F) | 将数学文献形式化；其 multibook 分支提供当前三书实验使用的多教材并行整合流程。 |
| [LIFT](https://github.com/wl-ma/LIFT) | 从形式化内容中构建可复用的 Lean 接口，将库整合与来源规格的恢复结合起来。 |

ReasLib 保存持续扩充的共同库；独立教材补全项目保存在 [ReasLibSources](https://github.com/wl-ma/ReasLibSources)，当前输入来自 [ReasBook](https://github.com/optpku/ReasBook)。

[教材目录](#教材目录) · [公共模块](#公共模块) · [实验结果](#实验结果) · [来源与版本](#来源与版本) · [参与贡献](#参与贡献)

| 当前库状态 | 记录 |
|---|---|
| 统一版本 | Lean **4.30.0**；固定 mathlib 提交，见下方版本记录 |
| 来源教材 | **3 本**；本批次每书选取 100 项 |
| 公共内容 | `ReasLib/` 中 [按主题浏览正式模块](ReasLib/) |
| 最近验收 | **300/300 项通过**；400 个依赖模块独立重编译通过 |
| 验收代码 | [`63f46bf`](https://github.com/wl-ma/ReasLib/commit/63f46bf6bfbc403c800e1faa5a1839b23e7cb774)，2026-10-14 |

统计对应最近一次已验收快照。300 项通过不等于新增 300 个公共定理，也不代表三本教材已完整验收。

## 教材目录

点击教材名查看本批次的来源声明、处理方式和最终名称；“库内源码”是整合后的教材副本，“上游来源”固定到输入提交。

| 教材 | 作者与版本 | 统一 Lean 版本 | 本批次通过 | 浏览 |
|---|---|---|---:|---|
| [Introduction to Real Analysis, Volume I](docs/books/lebl.md) | Jiri Lebl，2025 | 4.30.0 | 100/100 | [库内源码](Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025) · [上游来源](https://github.com/optpku/ReasBook/tree/f9674e6420188b5921fdbff7917aaf0e10cfa8a0/ReasBook/Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025) |
| [First-Order Methods in Optimization](docs/books/beck.md) | Amir Beck，2017 | 4.30.0 | 100/100 | [库内源码](Books/FirstOrderMethodsOptimization_Beck_2017) · [上游来源](https://github.com/optpku/ReasBook/tree/f9674e6420188b5921fdbff7917aaf0e10cfa8a0/ReasBook/Books/FirstOrderMethodsOptimization_Beck_2017) |
| [Analysis II](docs/books/tao.md) | Terence Tao，2022 | 4.30.0 | 100/100 | [库内源码](Books/Analysis2_Tao_2022) · [上游来源](https://github.com/optpku/ReasBook/tree/f9674e6420188b5921fdbff7917aaf0e10cfa8a0/ReasBook/Books/Analysis2_Tao_2022) |

各书的源码目录包含本批次之外的内容，表中的通过数量只针对选定条目。独立 Lebl 形式化任务不计入此表。

## 公共模块

按数学主题浏览当前 `ReasLib/`，链接直接打开 Lean 源码。模块是文件单位，不能与定理数量或本批次新增量等同。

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

本批次条目与公共内容的对应关系见各教材索引及 [300 项完整记录](docs/three-book-experiment/items.json)。索引同时保留复用 Mathlib、保留教材声明等结果；尚未生成跨教材的完整定理依赖图。

优化内容统一使用 `ReasLib.Optimization` 路径；`import ReasLib.Optimization` 汇总公共数学接口，也可直接导入具体模块；内部证明由相关模块引入。通用的凸分析、强制性、函数对称性、特殊函数与数列递推仍属于 `ReasLib.Analysis`。原 `Analysis/Optimization` 已迁移，不提供兼容入口；声明与证明保留，旧文件到现模块的对应关系见[目录迁移记录](docs/integration/optimization-layout.json)。

优化目录内部按递推、下降估计、收敛率和极限结论组织，近端基础与ADMM证明也按职责拆分；详见[模块指南](docs/algorithms.md)和[内部组织记录](docs/integration/optimization-internal-layout.json)。这些调整保留实质声明数量、数学陈述与原证明。

## 实验结果

| 批次 | 验收结果 | 详情 |
|---|---|---|
| 初始两书四项试点 | 4/4，三书批次结束时重新验证通过 | [历史说明](docs/initial-pilot.md) |
| 三书 300 项实验 | 300/300，最终独立审计通过 | [报告](docs/three-book-experiment/report.md) · [审计](docs/three-book-experiment/audit.json) · [条目索引](docs/three-book-experiment/items.json) |

独立审计覆盖 **236 个选中源文件及 400 个依赖模块**，检查 **6,175 个声明、其中 4,826 个定理**，未发现未完成证明、未登记证明义务或非标准公理。允许 `propext`、`Classical.choice`、`Quot.sound`。教材原文逐项语义对照、独立语义替换审计和全仓库回归不属于本次已完成范围。

## 来源与版本

| 对象 | 固定版本或证据 |
|---|---|
| 教材形式化来源 | [optpku/ReasBook](https://github.com/optpku/ReasBook)，`v4.30.0` 来源提交 [`f9674e6`](https://github.com/optpku/ReasBook/tree/f9674e6420188b5921fdbff7917aaf0e10cfa8a0) |
| 构库工具 | [M2F multibook 分支](https://github.com/imathwy/M2F/tree/codex/reaslib-multibook-dashboard)，三书批次记录提交 `96e20bd662787b8bb83776cc502fd44e8c3044cf` |
| Lean | [lean-toolchain](lean-toolchain)：`leanprover/lean4:v4.30.0` |
| mathlib | `c5ea00351c28e24afc9f0f84379aa41082b1188f` |
| 输入与证明证据 | [批次汇总及输入 SHA-256](docs/three-book-experiment/summary.json) · [来源文件校验值及编译记录](docs/three-book-experiment/audit.json) |
| 来源许可 | [SOURCE_LICENSE](LICENSES/ReasBook.LICENSE)；保留上游署名及来源信息 |

感谢上游教材形式化贡献者；原项目贡献记录见对应的 ReasBook 来源。来源教材的形式化贡献与本批次的构库处理分别记录，不将导入内容记作新完成的形式化。

早期 [provenance.json](docs/provenance/pilot.json)记录初始两书试点；三书实验以 `docs/three-book-experiment/` 的固定记录为准。修复与整合后的库内源码可能不同于上游输入，二者通过来源索引和提交记录追溯。

## 参与贡献

1. 优先复用已有教材项目，在 ReasLibSources 或原项目完成缺失内容与版本统一。
2. 登记来源、固定提交、条目编号和验证结果，检查是否已整合。
3. 将合格输入交给中央调度器；新材料进入后续批次。
4. 候选基于共同库最新版本验证后合入，记录对应的验收证据。

当前支持一个调度器内的多教材并行；不同机器的独立调度器尚不能自动共享队列。凭据、原始模型会话、编译缓存与临时候选不进入仓库。

## 许可证

ReasLib 采用与 ReasBook 一致的 [Apache License 2.0](LICENSE)。导入的形式化内容保留上游署名及适用声明，原始来源许可证保存在 [LICENSES/ReasBook.LICENSE](LICENSES/ReasBook.LICENSE)。该许可适用于仓库材料，不授予原教材的版权使用权。来源致谢见 [NOTICE](NOTICE)。
