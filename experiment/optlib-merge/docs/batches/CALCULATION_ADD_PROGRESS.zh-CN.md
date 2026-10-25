# Calculation 加法批次：本地实际进度

> 这是首批历史记录。当前 main 同步、标量实现与来源类型导出进度见 [2026-10-21 记录](PROGRESS_2026-10-21.zh-CN.md)。

实现提交：`e4b874b5ca1437a6b601a8b335c8070f775257f0`。仅在桌面 ReasLib 的 `optlib-merge` 工作，未推送远端。

本批将 OPTLIB-0549—0580 的 32 条梯度运算写入
`ReasLib/Analysis/Calculus/Gradient/Add.lean`，并从 `ReasLib.lean` 导出。
包括加减、负号、有限和、左右常数平移的 filter/within/at 与 gradient 版本。
保留 RCLike 泛型和原本无可微性假设的公式；原 Gradient_const_add / Gradient_sub_const
映射为小写 gradient_const_add / gradient_sub_const。

公共接口使用 mathlib 的梯度定义、Fréchet 导数和 toDual 加性，不依赖旧 Optlib 或恢复层。
CALC-ADD 不依赖三条乘法 equiv_lemma；冻结计划 v2 已移除该虚假依赖，v3 记录验证范围。
原始版权、作者及 Apache-2.0 来源已经保留。

## 实际通过的检查

| 检查 | 结果 |
| --- | --- |
| 固定工具链及依赖 | Lean 4.30.0；9 个依赖与 lake-manifest 提交逐一一致 |
| 核心串行编译 | 43 个 ReasLib 模块 + 公共入口，44/44 |
| 编译选项 | 显式使用项目的 `-DrelaxedAutoImplicit=false` |
| 原陈述在目标版本恢复 | 32/32；保留来源声明头与 section 上下文，仅运输有限和语法 |
| 使用示例 | 8/8；实数、复数、任意 filter/set、有限和、无可微性公式、既有优化轨道 |
| 传递公理审计 | 32 个公开证明 + 32 个恢复证明，64/64，仅 propext / Classical.choice / Quot.sound |

没有运行 `lake build`。原有 42 个核心源文件未修改。
没有声称已经编译 Books 的 1032 个文件或其余 Optlib 原文件；本批没有修改共享定义、实例或 simp 属性。
结构化记录含每个核心文件的摘要/命令/退出码，以及 64 份目标版本完整类型和公理依赖：
[calculation-add-validation.json](calculation-add-validation.json)。运行日志和缓存在忽略的 runtime/.lake 下。

## 为什么清单仍是验收中

源码完整上下文已冻结，4.30 下的恢复证明和完整类型已经检查。
但尚未在来源 Lean 4.13 环境导出原始 elaborated 类型，也未完成来源合同独立复核。
旧/新 Gradient.Basic 的定义已只读比对：gradient 和 within/at 使用相同数学表示；
filter 底层由旧式 x/L 参数迁到 L × pure x。该审阅不代替原始完整类型证书。

因此，本批 32 个来源项为 verifying（4/5 gate），CALC-ADD 为 verifying；
完整来源验收仍为 0，未勾选完成。source_recovery 的通过范围明确限定在目标版本运输，
不能用它替代仍待完成的 source_contract gate。没有伪称运行过独立 agent 或 M2F 引擎。

## 复现与下一批

依赖环境准备好后，在仓库根目录运行（串行）：

```sh
python3 experiment/optlib-merge/tools/check_calculation_add.py
python3 experiment/optlib-merge/tools/merge_list.py
```

验证工具不提升任何账本状态。依赖缺失应准备所需 import 闭包，不改 toolchain 来绕过检查。
先补完本批的来源类型证书与合同复核，再继续保留复共轭的 const_smul、乘常数、乘积、链式法则。
Calculation 尚余 35 项；之后进入 Differential/Lemmas → 凸性一阶条件 → 光滑上界 → GD。
