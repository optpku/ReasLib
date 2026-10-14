# ReasLib

**从已有教材形式化成果中提炼、复用并持续扩充的共同 Lean 定理库。**

ReasLib 使用 M2F multibook 分支并行整合多本教材，将通用内容汇入公共模块，同时保留教材来源和可核查的证明。教材的独立补全工作保存在 [ReasLibSources](https://github.com/wl-ma/ReasLibSources)。本仓库保持私有，供协作者共享。

[教材目录](#教材目录) · [公共模块](#公共模块) · [实验结果](#实验结果) · [来源与版本](#来源与版本) · [参与贡献](#参与贡献)

| 当前库状态 | 记录 |
|---|---|
| 统一版本 | Lean **4.30.0**；固定 mathlib 提交，见下方版本记录 |
| 来源教材 | **3 本**；本批次每书选取 100 项 |
| 公共内容 | `ReasLib/` 中 **22 个 Lean 模块** |
| 最近验收 | **300/300 项通过**；400 个依赖模块独立重编译通过 |
| 验收代码 | [`f123035`](https://github.com/wl-ma/ReasLib/commit/f123035ea71ea5ff48f1706cb0b69831fa8078cd)，2026-10-14 |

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
| 矩阵与二次函数 | [广义对角矩阵](ReasLib/Analysis/Matrix/Diag.lean) · [正定矩阵诱导内积](ReasLib/Analysis/Matrix/PosDef.lean) · [二次仿射函数](ReasLib/Analysis/Matrix/QuadraticAffine.lean) · [Spectahedron](ReasLib/Analysis/Matrix/Spectahedron.lean) |
| 度量与赋范空间 | [压缩映射](ReasLib/Analysis/MetricSpace/Contraction.lean) · [有限维 ℓp 范数](ReasLib/Analysis/Normed/Lp/PiLp.lean) · [半空间](ReasLib/Analysis/InnerProductSpace/Halfspace.lean) |
| 序与实数列 | [非负正交象限](ReasLib/Analysis/Order/NonnegativeOrthant.lean) · [正正交象限](ReasLib/Analysis/Order/PositiveOrthant.lean) · [上极限与下极限](ReasLib/Analysis/Order/LiminfLimsup.lean) · [中位数集合](ReasLib/Order/Median.lean) |
| 测度论 | [Lebesgue 测度](ReasLib/MeasureTheory/Lebesgue.lean) · [可测函数](ReasLib/MeasureTheory/MeasurableFunction.lean) |
| 拓扑 | [余可数拓扑](ReasLib/Topology/Cocountable.lean) |

本批次条目与公共内容的对应关系见各教材索引及 [300 项完整记录](docs/three-book-experiment/items.json)。索引同时保留复用 Mathlib、保留教材声明等结果；尚未生成跨教材的完整定理依赖图。

## 实验结果

![三书实验：逐书验收、依赖编译与费用概览](docs/three-book-experiment/overview.svg)

| 批次 | 验收结果 | 已记录 token | 标准价估算 | 详情 |
|---|---|---:|---:|---|
| 初始两书四项试点 | 4/4，三书批次结束时重新验证通过 | 29,075,208 | $3.09 | [历史说明](docs/initial-pilot.md) |
| 三书 300 项实验 | 300/300，最终独立审计通过 | 1,482,836,614 | $144.96 | [报告](docs/three-book-experiment/report.md) · [审计](docs/three-book-experiment/audit.json) |

三书输入 **1,453,159,836 token**（其中缓存输入 1,368,152,064），输出 **29,676,778 token**；缓存已包含在输入中。分书估算：Lebl **$40.00**、Beck **$46.33**、Tao **$58.64**；金额分别保留两位小数后可能与精确总额相差一美分。

费用采用 configured-provider 标准价，包含记录到的重试和返修。历史仍有 **307 个无用量会话**及 **1,687 条未核实实际模型的响应**，因此是已知估算而非完整账单；不含独立 Lebl 任务或外部协调助手费用。[精确用量、价格与核对口径](docs/three-book-experiment/summary.json)

独立审计覆盖 **236 个选中源文件及 400 个依赖模块**，检查 **6,175 个声明、其中 4,826 个定理**，未发现未完成证明、未登记证明义务或非标准公理。允许 `propext`、`Classical.choice`、`Quot.sound`。教材原文逐项语义对照、独立语义替换审计和全仓库回归不属于本次已完成范围。

<details>
<summary>查看构库决策与离线交互展示</summary>

本批次含对应决策的条目数：保留教材声明 261、保留局部辅助声明 33、复用现有库 23、提升到 ReasLib 11、移除冗余 3。一个条目可包含多种决策，不能相加作为总项数。

[交互展示文件](docs/three-book-experiment/index.html)支持进度回放、条目详情、费用图与声明搜索。克隆仓库后用浏览器打开即可，无需后台服务。GitHub 文件视图不执行 HTML；目前没有部署公开网站。

</details>

## 来源与版本

| 对象 | 固定版本或证据 |
|---|---|
| 教材形式化来源 | [optpku/ReasBook](https://github.com/optpku/ReasBook)，`v4.30.0` 来源提交 [`f9674e6`](https://github.com/optpku/ReasBook/tree/f9674e6420188b5921fdbff7917aaf0e10cfa8a0) |
| 构库工具 | [M2F multibook 分支](https://github.com/imathwy/M2F/tree/codex/reaslib-multibook-dashboard)，三书批次记录提交 `96e20bd662787b8bb83776cc502fd44e8c3044cf` |
| Lean | [lean-toolchain](lean-toolchain)：`leanprover/lean4:v4.30.0` |
| mathlib | `c5ea00351c28e24afc9f0f84379aa41082b1188f` |
| 输入与证明证据 | [批次汇总及输入 SHA-256](docs/three-book-experiment/summary.json) · [来源文件校验值及编译记录](docs/three-book-experiment/audit.json) |
| 来源许可 | [SOURCE_LICENSE](experiment/SOURCE_LICENSE)；保留上游署名及来源信息 |

感谢上游教材形式化贡献者；原项目贡献记录见对应的 ReasBook 来源。来源教材的形式化贡献与本批次的构库处理分别记录，不将导入内容记作新完成的形式化。

早期 [provenance.json](experiment/provenance.json)记录初始两书试点；三书实验以 `docs/three-book-experiment/` 的固定记录为准。修复与整合后的库内源码可能不同于上游输入，二者通过来源索引和提交记录追溯。

## 参与贡献

1. 优先复用已有教材项目，在 ReasLibSources 或原项目完成缺失内容与版本统一。
2. 登记来源、固定提交、条目编号和验证结果，检查是否已整合。
3. 将合格输入交给中央调度器；新材料进入后续批次。
4. 候选基于共同库最新版本验证后合入，发布对应的审计与用量记录。

当前支持一个调度器内的多教材并行；不同机器的独立调度器尚不能自动共享队列。凭据、原始模型会话、编译缓存与临时候选不进入仓库。
