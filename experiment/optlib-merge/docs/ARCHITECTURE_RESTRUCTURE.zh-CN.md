# ReasLib 目录与模块整理结果

2026-10-22；仅本地 `optlib-merge`，未 push。目录实现检查点 `add175ad3d80b4a5505cb6dfca801f519237070c`。
本轮只整理已有内容，新的 Optlib 合并与 `optlib` 后台续跑继续暂停。

依据已读取的 M2F multibook 固定提交 `35565ffb95dcd0c4ead20bc5b602c38488365bd2`：
[decision ladder](https://github.com/imathwy/M2F/blob/35565ffb95dcd0c4ead20bc5b602c38488365bd2/prompts/library_integration/kernel/decision_ladder.md)
和 [canonical migration](https://github.com/imathwy/M2F/blob/35565ffb95dcd0c4ead20bc5b602c38488365bd2/prompts/library_integration/cards/core/canonical_migration.md)。
按声明的稳定数学归属、最小依赖、假设与实例边界整理；来源章节和合库批次不作为公共目录的分类依据。
顶层 Optimization 是本库实际内容下的设计选择，并非 prompt 强制的目录名。

## 目录按数学归属组织

```text
ReasLib/
  Optimization/                  # 优化主题，独立于 Analysis
    Problems/                    # 问题与目标函数
    Constraints/                 # 可行集与约束
    Optimality/                  # 驻点、下降方向、约束边界
    Duality/                     # Lagrangian、值函数、对偶
    Proximal/
      Basic.lean                 # 统一近端关系及基础性质
      Real/                      # 实数情形的基础、存在性、最优性
      Scalar/                    # Linear、AbsoluteValue、Cubic、LogBarrier、Interval
      Operators/                 # 软阈值与硬阈值
    Algorithms/                  # GD、近端梯度、次梯度、镜像、可行性、步长
    Applications/                # 现有应用问题
  Analysis/
    Calculus/LSmooth/StrongConvex.lean
    InnerProductSpace/QuadraticUpperModel.lean
    SpecificLimits/QuadraticRecurrence.lean
    Normed/Coercive.lean
    SpecialFunctions/Huber.lean
    FunctionSymmetry/
    KurdykaLojasiewicz/
    Matrix/                      # 范数、内积、奇异值、谱及 Euclidean 表示
  LinearAlgebra/Matrix/           # 纯矩阵代数、trace、对称性、PSD/PD、二次型恒等式
  Geometry/Convex/Matrix/         # 双随机矩阵凸几何、spectahedron
```

Optimization 原有56个平铺模块改为48个分主题模块，通用内容回到分析基础。
`ScalarProximal` 按五个稳定计算族拆分，保留全部19个原声明；每族只导入所需依赖。
没有保留旧 `Analysis/Optimization` 的空壳路径或制造同义公共包装。
新增4个主题入口：`ReasLib.Optimization`、`ReasLib.Analysis.Matrix`、
`ReasLib.LinearAlgebra.Matrix`、`ReasLib.Geometry.Convex.Matrix`。

## 几个具体归位例子

| 原内容 | 当前 owner 与理由 |
| --- | --- |
| `is_l_smooth_on.strongConvex_gradient_pairing` | `Analysis/Calculus/LSmooth/StrongConvex`；它描述光滑强凸函数，不需要迭代轨道。收缩和收敛率仍由 GD 模块拥有。 |
| `inv_two_mul_norm_sq_le_sub_of_quadratic_upper_model` | `Analysis/InnerProductSpace/QuadraticUpperModel`；保留任意向量场的原假设，去掉基础分析对优化算法层的反向导入。 |
| 二次递推与倒数增量 | `Analysis/SpecificLimits/QuadraticRecurrence`；属于一般序列估计，可供不同算法使用。 |
| trace 恒等式、PSD/PD 集合、矩阵配方 | `LinearAlgebra/Matrix`；Euclidean kernel-ray、qNorm、范数与内积桥仍留 Analysis。 |
| Birkhoff 凸组合、spectahedron | `Geometry/Convex/Matrix`；纯 orthostochastic 代数分别回到既有 OrthogonalGroup/Permutation。 |

`TraceRepresentation` 现有完整类型均涉及 EuclideanSpace，本轮保留在 Analysis。
`Coercive` 现有接口明确使用范数，本轮整体归 Normed；未为目录整齐另作数学一般化。
Frobenius 的 scoped 实例正文和作用域保持原状。

## 来源与归并记录

- 保留全部815个来源 ID、原始合同、恢复义务、声明名和原实现提交；447项仍为已验收，未新增来源验收。
- 累计377条原 theorem/lemma 对应244个主接口：130条新增、112条既有定理、2条既有定义；另10条公开 helper，累计140条新增公共定理。本次新增公共数学声明为0。
- 88组多对一、4组多对多保持原统计；目录移动和拆文件不计为新的数学归并。
- 44项来源的当前目标文件发生变化。当前 owner 另用 `owner-revisions.json` 记录，保留原实现锚点，不重写历史批次证据。
- `MERGE_LIST.md`、`MERGE_UNITS.md`、`MERGE_STATISTICS.md` 由当前账本重新生成。

## 验证范围与结果

- 352条 core/root 记录通过：85个受影响模块及根入口串行重编；267个未受影响模块凭精确源码与未变导入闭包保留证据。
- 178个既有来源恢复、使用、完整类型及公理检查文件重新通过；3个新主题/代数/根入口测试通过，新增5个使用证明。
- 79个直接受影响或历史选定的教材使用文件，以及175个前置模块全部通过。这项“教材回归”检查的是调整目录后原有证明仍能编译；没有新增教材数学内容。真实编译教材支持的两种模块根。
- 541条受影响公共声明完整类型、115个定义体逐项保真。15处可约实例表达式差异通过 Lean 内核的完整表达式等式证书；其中1处精确的编译器私有 Prop 证明名随模块迁移。结论是定义等价，未声称原始表达式逐字相同。
- 原来源完整类型、公理与数据检查证书体全部重验；公理集合逐项未变，仅含原允许的标准三项。没有 sorry/admit/新增 axiom。
- 既有教材与测试只调整 imports 和空白；其中两份 KL 测试补齐原缺失的文件末尾换行，不涉及数学或证明内容。
- 消费者断点记录绑定10,761项源码、固定依赖及工具/规划输入；上下文变化必须重新验证。没有把中断的旧轮记为成功。
- 固定 Lean 4.30.0 和 mathlib 提交未改；补齐官方固定版本缓存，串行编译14个缺少缓存的依赖。未运行 `lake build`。

本轮未全量构建所有 Books 下游章节/整书汇总，也未合并或构建余下 Optlib 内容。
文件数从338增至351，加根入口共352。增加的13个文件来自标量计算族拆分（+4）、矩阵代数/分析分层（+4）、光滑强凸共享桥下沉（+1）及主题入口（+4）；文件数变化本身不是合库收益。

## 复核与恢复

权威文件均在 `experiment/optlib-merge/`：

- `docs/architecture-001-plan.json`：冻结迁移及验证范围。
- `docs/architecture-001-candidate.json`：旧/新路径、摘要及逐声明 owner。
- `docs/architecture-001-validation.json`：编译、类型/数据运输、消费者及不可变证据清单。
- `docs/architecture-001-independent-review.json`：绑定上述精确摘要的独立审查。
- `docs/owner-revisions.json`：已接受的当前 owner 版本。
- `runtime/architecture/`：本地完整表达式、内核证书及运行日志，Git 忽略。

当前验收命令：

```sh
python3 experiment/optlib-merge/tools/merge_list.py
python3 experiment/optlib-merge/tools/check_merge_statistics.py
python3 experiment/optlib-merge/tools/check_architecture.py
python3 experiment/optlib-merge/tools/check_owner_revision_integrity.py
```

旧批次验证记录是历史证据，不能直接当作本次目录状态重新执行的证书。
当前迁移校验器只支持这第一个显式 owner revision；后续修改 owner 或恢复合库时须先扩展、复核新的验证基线，不能跳过旧合同检查。
恢复新的 Optlib 合并须有用户指令；后台继续 PAUSED。本地分支仍唯一为 `optlib-merge`，未经明确新授权不 push。
