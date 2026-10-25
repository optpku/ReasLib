# Calculation 全部 67 条的目标版本整合与恢复

仅在桌面仓库 `optlib-merge` 本地工作。未经用户明确允许，不 push、不创建远端分支、
不创建/更新 PR，不修改 main 或其他分支。每批持续维护来源覆盖与定理归并两套记录。

本批数学实现提交：`0373bf4ec14ef9470b00615fb48d7beef58e8932`。在此前 Add/SMul 的 52 条恢复基础上，
补齐乘积、链式及三条对偶表示 helper，共新增 8 条公共定理，恢复余下 15 个来源结论。
Calculation 现在 **67/67 有目标版本恢复证明**；跨版本完整合同独立复核仍待完成，
五个设计单元与 67 个来源记录均为 `verifying`，最终验收数仍为 0。

## 合库结果及数量

| 单元 | 原 theorem/lemma | 新增公共定理 | 直接复用既有接口 | 处理方式 |
| --- | ---: | ---: | ---: | --- |
| CALC-ADD | 32 | 32 | 0 | 统一梯度与导数表示，保留各层实际用途 |
| CALC-SMUL | 20 | 10 | 0 | 泛型与实数特化共用接口，10 组二合一 |
| CALC-MUL | 6 | 3 | 1 | 2 组二合一；另保留泛型值公式并复用 main 实数值公式 |
| CALC-COMP | 6 | 5 | 0 | 通用 filter 定理承接原 comp_of_mem，1 组二合一 |
| CALC-BRIDGES | 3 | 0 | 2 | 组合既有一般代数定律，不新增 helper |
| 合计 | **67** | **50** | **3** | **13 组多对一 + 1 个多对多复用组件** |

67 个来源条目由 53 个不同公共目标接口承接，其中 50 个新增、3 个既有。
三条 helper 的 3→2 是来源—依赖关系的组合复用，不能当成原式与两条一般定理的等价声明。
因此不直接计算混合范围的压缩百分比。逐组对应、依据和恢复证据见
[归并统计](../../MERGE_STATISTICS.md)。原库 695 条 theorem/lemma 候选尚有 628 条未进入实现范围。

## 具体数学接口

- `ReasLib.Analysis.Calculus.Gradient.Mul`：`HasGradientWithinAt.mul`、
  `HasGradientAt.mul` 和 `gradient_fun_mul`，保留共轭系数和 RCLike 一般性。
  main 原有 `gradient_mul` 的名字、类型及求和顺序完全保留，来源实数值公式由它恢复。
- `ReasLib.Analysis.Calculus.Gradient.Comp`：从 filter 的链式法则出发，提供 MapsTo 的
  within、混合 at/within、at 和梯度值接口。旧 `comp_of_mem` 实际只有 Tendsto 条件，
  直接特化 filter 定理恢复，公共库不新增这个 wrapper。
- 原 `equiv_lemma_*`：使用 mathlib 的 `map_add` 和
  `SemilinearMapClass.map_smul_inv`；原始三个陈述在恢复层各自保留并编译。

核心模块不依赖来源恢复层，不新增梯度、光滑性或算法轨道定义，不新增公开 helper。
复合函数梯度已经用于既有 `gradient_method` 的迭代公式。

## 验证与范围

| 检查 | 结果 |
| --- | --- |
| 固定环境 | Lean 4.30.0；全部数学依赖 HEAD 与 manifest 精确一致 |
| 当前核心与入口 | 279 条记录：276 个既有核心源摘要完全匹配；新 Mul、Comp 和改动入口串行重编译 |
| 原声明恢复 | 加法 32 + 标量 20 + 本批 15 = 67，全部重新编译通过 |
| 组合使用检查 | 8 + 7 + 8 = 23，通过 |
| 类型与公理导出 | 120 个不同声明；仅依赖 propext、Classical.choice、Quot.sound 或无公理 |
| 教材消费者 | Beck Definition 5.1、Algorithm 8.1、Tao Chap06 section04_part3，3/3 |
| main 既有梯度接口与构建设置 | Gradient.lean、lean-toolchain、lakefile、manifest 与批前完全一致 |

复数检查包含 z² 在 i 处梯度为 -2i，以及乘 i 两次的梯度为 -1；集合内检查明确区分
MapsTo 与 Tendsto。验证未运行 lake build，未重编译全部 Books 或其余 Optlib。
结构化证据：[本批验证](calculation-completion-validation.json)；
冻结计划：[声明映射与语义边界](calculation-completion-plan.json)。
旧核心记录保留历史日志路径，可通过 [迁移映射](../../relocation.json) 定位，不改写旧证据。

原始 Calculation 已在 Lean 4.13 编译并导出 67 项完整类型；本次导出 4.30 对应类型，
不把目标版本恢复和使用检查冒称为独立跨版本语义验收。

## 复现与下一批

在桌面仓库根目录运行：

```sh
python3 experiment/optlib-merge/tools/check_calculation_completion.py
python3 experiment/optlib-merge/tools/merge_list.py
python3 experiment/optlib-merge/tools/check_merge_statistics.py
```

实现后的单元依赖已修正：Mul/Comp 直接使用 mathlib，不依赖来源 helper 恢复单元。
冻结的实现前计划保留原有设计，当前依赖及其修改理由见 integration-units.json。

下条实施链为 `Differential/Lemmas → ConvexFunction → 无约束最优性 → Lsmooth → GD`。
先核定 Lemmas 的 33 项原结论与 mathlib/main 的对应，按声明依赖抽取共享估计，
不机械复制旧文件；同时保留 Calculation 的来源合同复核待办。
