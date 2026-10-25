# ReasLib 目录与数学归属审查

2026-10-22；本地 `optlib-merge`；数学实现检查点 `507fb64187e7023ddd39f2efab8e647a6735acb3`。
状态：**L1Space 手头批次已验收，合库与后台续跑已按用户要求暂停。本文是架构建议，尚未移动公共文件或修改 Lean 声明。**

目前确有零散之处。此前对逐项恢复、编译和归并记录做得较细，但对跨批次的模块凝聚与目录整体审查不足。问题包括数学归属不准、通用引理落在算法层、同一主题大小文件并存，以及根入口缺少整体规划。目录审查不能用文件数或编译成功替代。

## 结论与判断标准

建议将优化作为顶层主题 `ReasLib/Optimization/`，与 `Analysis/`、`LinearAlgebra/`、`Geometry/` 并列；其中算法、最优性、对偶和近端理论分主题组织。基础分析仍由 Analysis 拥有，纯代数由 Algebra/LinearAlgebra 拥有。数学主题可以依赖多个基础领域，目录不要求每个跨领域主题都嵌入其某一个依赖领域。

把 Optimization 留在 Analysis 下也是一种可行约定，multibook 没有禁止。但本库已有优化问题、约束、对偶、算法及应用，继续把它视作分析子目录并平铺，难以表达其完整职责。我建议顶层方案；必须同时纠正归属和模块粒度，只改目录前缀不够。

Matrix 也不宜整体归入 Analysis，亦不宜整体搬入 LinearAlgebra。按声明的实际数学内容分成：

- `LinearAlgebra/Matrix`：矩阵代数、trace、对称性、正定性中的代数部分、二次型恒等式。
- `Analysis/Matrix`：范数、内积、奇异值、谱分析及其分析接口。
- `Geometry/Convex/Matrix`：双随机矩阵的凸组合、Birkhoff、spectahedron 等凸矩阵几何。
- `Optimization`：关于这些对象的优化问题、最优性与算法；不能仅因一个集合用于 SDP 就把集合定义归算法。

以上是根据当前代码的设计判断，不是 prompt 强制的顶层目录名称。每个具体迁移仍需声明级 canonical 搜索及冻结 write-set。

## multibook 的实际要求

本次通过 GitHub 后台读取固定 M2F 提交 `35565ffb95dcd0c4ead20bc5b602c38488365bd2` 的以下原文，并结合当前 Lean 源码审查：

- [Decision ladder](https://github.com/imathwy/M2F/blob/35565ffb95dcd0c4ead20bc5b602c38488365bd2/prompts/library_integration/kernel/decision_ladder.md)：先确认独立于来源的数学含义，搜索已有 owner，选择最窄稳定归属和最小依赖闭包；拒绝反向层级、重复包装和人为杂物模块。其原话是 “Compilation is evidence of elaboration, not evidence that the abstraction is good.”
- [Canonical migration](https://github.com/imathwy/M2F/blob/35565ffb95dcd0c4ead20bc5b602c38488365bd2/prompts/library_integration/cards/core/canonical_migration.md)：逐声明在 reuse/promote/keep_source/keep_item_local/remove 中作出决定；来源章节、批次和工作历史不构成数学归属。迁移后移除已空的来源侧 scaffolding。
- [Agent P](https://github.com/imathwy/M2F/blob/35565ffb95dcd0c4ead20bc5b602c38488365bd2/prompts/library_integration/roles/agent_p_planner.core.txt)：审核实际类型、owner 与导入闭包；一次性辅助保持 private；规划可以通过 REVISE 扩大到必需的旧 owner 和直接消费者，不以原 write-set 为由拒绝合理重构。
- [Manifest contract](https://github.com/imathwy/M2F/blob/35565ffb95dcd0c4ead20bc5b602c38488365bd2/prompts/library_integration/kernel/manifest_contract.md)：保留声明动作、文件变更/摘要、无环 proof-unit 依赖、编译及最终审查证据。

因此，multibook 要求可审计的数学迁移，并没有要求“一批一个新文件”或“已验收 owner 永远不可修改”。也不能把其删除空来源桥的规定误解为禁止所有有明确用途的库级主题导入入口。

## 当前规模与问题证据

当前 `ReasLib/` 下有 **338** 个 Lean 文件，加根 `ReasLib.lean` 共 **339** 个 core/root 记录。其中 Optimization 56、Analysis/Matrix 14、LinearAlgebra/Matrix 4。附带 [architecture-review.json](architecture-review.json) 记录这 74 个文件的摘要、直接 imports 和候选归属，供后续精确规划使用；均为 proposed，非冻结迁移计划。

以任务说明集中前的 `f9d0d22^` 作为对照，Optimization 当时已有 38 个模块，之后增加 18 个；Analysis/Matrix 的 14 个模块当时已存在。因此这是既有结构与本次扩展共同需要解决的问题；并非所有零散文件都由这次 Optlib 合库新建。

| 现状与实际声明 | 问题 | 建议归属 |
| --- | --- | --- |
| `Analysis/Optimization/QuadraticUpperModel.lean` 的 `inv_two_mul_norm_sq_le_sub_of_quadratic_upper_model` | 任意向量场的二次上模型/最小值差估计，无迭代轨道；`Calculus/LSmooth/Cocoercive.lean:10` 反向导入它 | 一般分析的二次上模型；先检查相邻 `Convex/QuadraticUpperModel`，保持一般向量场接口不被凸性或梯度假设收窄 |
| `GradientDescentStrongConvex.lean` 的 `is_l_smooth_on.strongConvex_gradient_pairing` | 光滑强凸函数的双点不等式，与 GD 轨道无关 | Convex 与 LSmooth 的共享桥；step contraction、trajectory rate 留算法 |
| `QuadraticStepRecurrence.lean` | 实序列递推、倒数增量、折半次数及界 | 一般序列估计主题；不依赖 Optimization |
| `Coercive.lean` | norm→∞、cocompact 与下半连续函数的极小值存在性 | 拓扑极值通用部分对齐已有 `Topology/Semicontinuity/CompactMinimizers`；范数强制性特化留分析 |
| `KurdykaLojasiewicz/{Basic,Desingularizer,Noncritical,Uniform}` | Basic/Uniform 已是一般拓扑/伪度量空间与 slope 接口 | 统一 `Analysis/KurdykaLojasiewicz`；非临界次微分桥保留最小导入，不反向依赖算法 |
| `SymmetricFunction/AbsoluteSymmetry/PermutationSymmetry/NormDependent` | 函数不变性、径向表示与因子分解，不要求凸性或求解算法 | 函数对称性主题；不得仅因用于优化就归 Optimization，也不能无条件归 Convex |
| `RealProximal` 11 行、Existence 31 行、Optimality 67 行 | 同一主题导航分散，但假设层级确有不同 | 统一 `Proximal/Real/{Basic,Existence,Optimality}` 或合适既有 owner；若依赖/实例/消费者相同，再合并薄桥 |
| `ScalarProximal` 917 行 | 绝对值、幂函数、log barrier、区间等计算族混在一处 | 按稳定计算族拆分，统一 prox 主定义；避免反过来每条公式一文件 |
| `Algebra/Order/WeightedPotential` | 已被两种加速方法复用 | 保留，是一般数学下沉的正面例子 |

短文件不必然零散。16 行的 `AugmentedLagrangian` 拥有一个通用连续对偶定义，能独立于具体 ADMM 使用；KL Basic 也有独立假设层级。不能为了压缩文件数强行合并，造成轻量定义导入全部重定理。

## 建议的优化主题结构

以下展示职责，不要求每个叶子都新建目录或文件；优先利用已有 owner。

```text
ReasLib/
  Algebra/、Order/、Topology/、LinearAlgebra/ ...   # 通用基础
  Analysis/
    Calculus/、Convex/、InnerProductSpace/ ...
    Matrix/                                      # 矩阵分析
    KurdykaLojasiewicz/                           # 一般 KL 理论
    ...                                          # 通用序列估计、函数对称性
  Geometry/Convex/Matrix/                         # 凸矩阵几何
  Optimization/
    Problems/、Constraints/、Optimality/、Duality/
    Proximal/                                    # 统一关系、存在性、最优性及计算
    Algorithms/
      GradientDescent/、ProximalGradient/
      Subgradient/、MirrorDescent/、Feasibility/ ...
    Applications/
```

Proximal 是否需要进一步分 `Basic/Optimality/Real/Operators/Examples`，由实际 import 与稳定声明集合决定。`FixedIteration` 是有限步长选择的优化问题，适合 Stepsize 主题；`PartialAveraging` 当前定理涉及 feasible sublevel 和算法历史，应留算法应用层，而其已抽出的范数平均数学不必随之上移。

库级主题入口应有明确使用需求、语义一致、控制导入成本；不能只加一排 import 来掩盖内部归属。当前根入口混合 `import` 与 `public import` 并逐批追加；重整时还需验证导出可见性与有代表性的独立 import 使用，不能只检查内部文件编译。

## Matrix 的逐文件分诊

| 当前 Analysis/Matrix 文件 | 建议动作与理由 |
| --- | --- |
| `Diag` | 整体归 `LinearAlgebra/Matrix`；`IsGeneralizedDiag`、对角矩阵交换和分块零项判据均为代数/有限有序指标结论。是否进一步一般化系数需独立证据，本轮不改类型。 |
| `Frobenius` | 按声明拆。`trace_transpose_mul_eq_sum_entrywise_mul` 与 `trace_transpose_mul_eq_sum_sq_entries` 属代数；`frobeniusInnerProductSpace`、范数公式和 inner/trace 桥留分析。迁移必须保持 `Matrix.Norms.Frobenius` scoped instance 行为。 |
| `Symmetric` | `IsSymm.isHermitian_of_real`、集合/成员和秩一矩阵代数部分下沉；Euclidean/Riesz 配对表示留分析适配。 |
| `PosDef` | PSD/PD 集合、成员和包含关系检查已有 canonical 后下沉；`qNorm`、诱导内积、正交投影存在唯一性留分析。 |
| `QuadraticAffine` | dotProduct/mulVec 交换、配方等公式归二次型代数；现有 EuclideanSpace 包装需分离表示桥，不能整文件直接去掉分析 imports。 |
| `TraceRepresentation` | 线性 trace 表示对齐既有 `LinearAlgebra/Matrix/Representation`；Frobenius adjoint、inner 桥留分析。 |
| `DoublyStochastic` | trace/orthostochastic 代数等式先下沉；Birkhoff、凸组合及相关凸几何归 `Geometry/Convex/Matrix`，一般重排不等式仍由 Order 拥有。 |
| `Spectahedron` | 当前仅 PSD∩trace=1 定义和成员等价，归凸矩阵几何；不需要算法或矩阵范数层。 |
| `Spectrum`、`Fan`、`SingularValues`、`OperatorNorm`、`Schatten`、`KyFan` | 留矩阵分析主题有依据。此为模块级判断，不保证其中每条代数辅助都已处在最佳 owner。 |

现有 `LinearAlgebra/Matrix/{Dual,OrthogonalGroup,Permutation,Representation}` 四个文件不导入 Analysis，其基本方向合理。不是再造一套平行 Matrix API；应复用已有表示与 mathlib 定义。

## 文件粒度、迁移证据与验收

粒度依据是数学职责、真实消费者、导入成本和实例边界。共享主题且依赖相同的薄文件应合并；独立基础定义、不同假设层级可以分文件；仅一次使用的证明辅助应 private；同一概念不因来源/批次不同产生平行名字。

本地 `tools/merge_statistics.py:166–171` 等目前把 owner 现有全文与每个实现提交逐字比较，`tools/check_batch.py` 又假设旧 core 全部不变。这样能快速复用历史证据，却不适合作为长期不可变规则，客观上鼓励“已有文件不动，再建扩展文件”。这是本任务工具的工程限制，不是 multibook 要求。

重整时应新增可审核的 owner revision/relocation 记录：旧提交/路径/摘要、新提交/路径/摘要、保留或改变的声明及完整类型、迁移原因、消费者闭包和新验证证据。旧合同与历史证据保留，当前 owner 显式指向新版；受影响的证据失效后重编，不能仅把 hash 检查删除，也不能静默把历史摘要改成新的。稳定的 815 来源 ID、原完整陈述和恢复义务都不变。

直接 imports 扫描显示：Optimization 被25个 ReasLib、55个 Books、26个合库测试文件直接导入；Analysis/Matrix 被8个 ReasLib、20个 Books 文件直接导入；LinearAlgebra/Matrix 被4个 ReasLib、9个 Books 文件直接导入。各组内部去重，组间可重叠，**不能相加称为总回归数**。实际迁移必须进一步取传递消费者闭包并串行验证。

## 恢复后建议先完成的结构事务

1. 冻结声明级迁移图、依赖/实例边界和 write-set，先设计可审计 owner revision 支持；这一步本次尚未实现。
2. 优先纠正层级倒置：一般上模型、强凸光滑 pairing、一般序列估计下沉，更新直接消费者和根导出。
3. 先做容易判断的 Matrix 代数迁移，再拆混层文件；保持声明名和 namespace，确需变化时逐项记录表示桥。直接更新受控消费者，临时兼容路径必须有退出计划，不永久堆积同义包装。
4. 将剩余优化主题归入顶层 Optimization，并统一 Proximal/Algorithms 导航；通用 KL/函数对称性单独归位。有限步骤事务逐个验收，避免一次搬完再修。
5. 每个事务使用固定 Lean/mathlib、串行 `lake env lean`，验证新 owner、全部受影响 ReasLib 闭包、来源恢复、受影响 Books/使用例、实例与完整类型/公理；不运行 lake build。迁移不新增来源完成数，不虚增归并组数。
6. 结构清理完成后，再依真实依赖恢复余下 Optlib 合库。未完成的所有来源仍在账本中，不因目录整理丢失。

本次到此暂停：**没有执行上述结构迁移，也没有启动下一批证明**。恢复合库需用户指令；后台保持 PAUSED。

## 已完成的手头检查点

L1Space 十二来源 0683–0694 完成全部 gate，累计 **447/815**。其中377条原 theorem/lemma 对应244个主接口（130新增、112既有定理、2既有定义），另10条公开 helper，共140条新增公共定理。88组多对一，4组多对多；数据来源另计。

L1验证保存339 core/root记录、447来源恢复、342使用例、1024完整类型/公理审计和109数据体；其中旧证据按精确摘要保留，本轮不是全部从头重编。新 owner/root、受影响旧 umbrella、5个选定 Books 和旧证书体已串行通过；不是整个 Books 或未合库 Optlib 的全量编译。已知 unnecessarySeqFocus warnings 保留记录，均exit0。无 sorry/admit/新增 axiom，未运行 lake build，未 push。

完整账本和证据仍集中在 `experiment/optlib-merge/`，来源统计见 `MERGE_LIST.md`、`MERGE_UNITS.md`、`MERGE_STATISTICS.md` 及 L1 批次报告。
