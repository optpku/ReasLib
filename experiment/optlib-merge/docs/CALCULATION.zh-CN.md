# Calculation 首批合库方案

状态：Calculation 全部 67 项已实现目标版本恢复，5 个单元进入验收。新增公共定理 50 条、直接复用既有接口 3 条；原始完整合同的最终验收仍为 0/67。

实际证据与剩余事项见 [最新进度](batches/PROGRESS_CALCULATION_COMPLETE.zh-CN.md)。

## 为什么先从这里开始

`Optlib/Differential/Calculation.lean` 只 import mathlib，是原始文件 DAG 的五个根之一。
它在保守的来源 import 图上影响另外 35 个文件（包含聚合入口），适合作为优化主线的
优先起点。来源文件有 67 项 theorem/lemma 候选，ID 为 OPTLIB-0535 至 OPTLIB-0601。

完整来源合同的源码与 section 上下文固定在
[`contracts/Calculation.source.lean.txt`](contracts/Calculation.source.lean.txt)，
SHA-256 与来源 inventory 一致。每项原始多行声明头保存在
[`calculation-plan.json`](calculation-plan.json)。来源已在 Lean 4.13 编译并导出 67 项完整类型，目标 4.30 的 67 项恢复类型也已导出；
声明头本身仍不能替代完整隐式 binder 与实例核对。

## 已核对的目标基础

针对目标固定 mathlib 提交 `c5ea00351c28e24afc9f0f84379aa41082b1188f` 下载并只读检查了
8,094 个 Mathlib Lean 源文件。Gradient 目录只有 Basic.lean；它已有 HasGradientAtFilter、
HasGradientWithinAt、HasGradientAt、gradient、toDual 表示与梯度唯一性/提取等基础 API。
这 67 个来源名称的字面搜索没有命中；这只排除了同名文本，不能代替语义等价和别名审查。

Add/Mul/Comp 的 Fréchet 导数结果已存在，应利用它们的证明：

- FDeriv.Add：HasFDerivAtFilter.add/const_smul/sum/neg，以及无可微性前提的
  fderiv_add_const、fderiv_const_add、fderiv_neg；
- FDeriv.Mul：HasFDerivAt.mul、HasFDerivWithinAt.mul 与乘常数结果；
- Deriv.Comp：HasDerivAtFilter.comp_hasFDerivAtFilter；
- InnerProductSpace.Dual：toDual 与半线性映射的加法、负号、有限和、标量运输。

核查记录见 [`calculation-canonical-audit.json`](calculation-canonical-audit.json)。
上述是初始审查结论；当前 67 项的实际目标及恢复证据已写入账本，跨版本合同独立复核仍待完成。

## 建议的公共 owner

沿用目标已有数学目录风格，按以下数学主题组织模块：

| 候选模块 | 内容 |
| --- | --- |
| `ReasLib/Analysis/Calculus/Gradient/Add.lean` | add、neg、sub、sum、常数平移及其派生式 |
| `ReasLib/Analysis/Calculus/Gradient/SMul.lean` | 已实现共轭标量与左右乘常数规则，10 条泛型接口恢复 20 个原式 |
| `ReasLib/Analysis/Calculus/Gradient.lean` | main 实数 gradient_mul 保持；泛型扩展在 Gradient/Mul.lean |
| `ReasLib/Analysis/Calculus/Gradient/Mul.lean` | 3 条泛型乘积接口；main 实数值公式直接复用 |
| `ReasLib/Analysis/Calculus/Gradient/Comp.lean` | 5 条链式接口恢复 6 个原式，comp_of_mem 由 filter 特化 |

实际 namespace 使用 HasGradientAtFilter、HasGradientWithinAt、HasGradientAt、gradient
等数学 owner 的自然接口，精确名字在完整类型及消费者审查后冻结。Add/SMul/Mul/Comp 已实现并从 ReasLib 公共入口导出；main 既有实数乘积接口保持不变。不复制新的梯度定义，也不新增一个 Optlib 子库依赖。

五个设计单元对应 3/32/20/6/6 项来源记录：

- CALC-BRIDGES：三条 equiv_lemma_*。优先直接复用 semilinear map 的已有定律，
  必要的辅助保持 private；原公开 helper 的来源规格仍独立核对/恢复。
- CALC-ADD：32 项线性与平移运算。
- CALC-SMUL：20 项泛型标量、左右乘常数与实数特化。
- CALC-MUL：6 项泛型乘积与实数特化。
- CALC-COMP：6 项链式法则。

这不表示将新增 67 个公共定理；例如 13 个带撇实数版优先由 RCLike 版特化，乘常数
与 const_smul 共享核心。只在真实消费者需要稳定 method facade 时保留必要的派生 API，
不为了旧名称制造重复 wrapper。Gradient_const_add/Gradient_sub_const 的公共命名应与
小写 gradient_* 风格统一，旧名字通过来源映射保留。

## 实现顺序

1. **类型与表示基线**：在 4.13 来源上下文提取完整类型，核对 4.30 梯度定义与 toDual。
   先处理三条代数辅助的数学含义；如果已有 map_* 定律足够，记录复用并给恢复证书。
2. **线性运算核心**：先 filter 层 add、neg、sum；再从它们导出 sub 和常数平移。
   每一规则再给 within/at 版本以及真正需要的 gradient 等式。
3. **标量运算核心**：在 RCLike 上保留 conjugation，建立 const_smul；再处理左右乘
   常数、实数特化。不能把原复数版本简化成只支持 ℝ。
4. **乘积法则**：从 FDeriv 的乘积结果和 toDual 半线性运输得到梯度版，不重做乘积
   可微性证明。实数版用消去共轭的特化恢复。
5. **链式法则**：给 filter 层组合与 Tendsto 条件，再导出 MapsTo 的 within 形式、
   混合 at/within 形式及 gradient_comp。它与部分线性核心相互独立，放后是实施优先级。
6. **整文件来源恢复与消费者检查**：67 项每项一个明确的恢复对应；通过后逐项验收。

这是受检源码支持的实施顺序，不是已 elaborated 的最终 proof-unit DAG。内部依赖、
最终声明边界和 proof units 在实现前冻结；抽象变化后重新更新。

## 这次迁移特别需要避免的语义改变

### 共轭

toDual 是半线性的。原 `const_smul` 使用 `starRingEnd 𝕜`，原复数乘积式也对函数值
取共轭；链式法则中的外层导数同样要结合标量 gradient 与 deriv 的共轭关系理解。
不能按实数公式机械迁移 RCLike 版本。需要分别检查实数和复数的代表性应用。

### Filter 版本升级

4.30 的 HasFDerivAtFilter 在两点 filter 上表达，HasGradientAtFilter 则使用
`L ×ˢ pure x`。目标 `HasDerivAtFilter.comp_hasFDerivAtFilter` 接受
`Tendsto (Prod.map f f) ... ...`。来源的旧调用额外显式传入 x，不能原样复制。
实现时应运输 Tendsto/pure 条件并调用当前 API；兼容 deprecated helper 只能作为
临时核对，不把旧调用约定固化为新公共接口。

### 原本没有可微性假设的公式

gradient_add_const、Gradient_const_add、gradient_neg、Gradient_sub_const、
gradient_const_sub 的原式没有 DifferentiableAt 前提。这些公式利用 fderiv 的全局
约定；如果只从 HasGradientAt 的提取公式推导并额外加可微性，就没有恢复原命题。
它们应使用原本适用的 fderiv 恒等式运输，保持原假设范围。

### Within 与来源局部环境

HasGradientWithinAt 的传播与 gradientWithin 的具体取值等式应分开审查；后者可能
需要额外的 UniqueDiffWithinAt，不能未经核对扩展成一个含隐藏前提的新接口。
来源的 local notation、`checkBinderAnnotations false` 和多套标量结构也不能无审核
地复制到新公共模块。使用标准 scoped Gradient，逐项核对实际采用的实例。

## 完成标准与接下来的消费者

- 公共模块只使用 Mathlib/既有 ReasLib，保留源作者和 Apache-2.0 署名。
- 来源恢复证书逐项核对完整原类型，调用最终 API；实数版、旧别名与 helper 的恢复仍
  单独记录。公共 core 不能反向依赖恢复证书或旧 Optlib 证明。
- 每个相关 proof unit 完成；无 sorry、admit 或新增自定义 axiom。逐模块
  `lake env lean`，不运行 `lake build`。
- 先检查可迁移的最小代表 consumer；随后进入 Differential/Lemmas 和
  ConvexFunction。当前目标 Books 中受新公开名字、simp、实例影响的 consumer 也要检查。
- 原始直接 consumer 有六个：ConvexFunction、Farkas、Differential 聚合入口、
  Differential/Lemmas、Differential/Subdifferential、Constrained_Problem。它们没有
  被本次规划自动复制到目标，不能现在宣称六个都已编译通过。
- 某个单元完成不自动代表全文件完成；原清单 67 项分别满足五项验收证据才打勾。

已安装项目固定的 Lean 4.30，并按 lake-manifest 准备精确版本依赖。当前 278 个核心模块和公共入口共 279 条记录一致，其中旧 276 个模块复用精确源码摘要的历史编译记录，
新 Mul/Comp 与入口已按项目选项串行编译；未改 toolchain、lakefile 或 manifest。67 项原声明头及
section 上下文已在 4.30 恢复，完整类型和公理依赖已经导出；原始文件也已在 Lean 4.13 编译并导出全部
67 项完整类型。跨版本合同独立复核仍待完成，来源最终验收与目标版本恢复分别记录。

逐项表：[CALCULATION_DECLARATIONS.md](CALCULATION_DECLARATIONS.md)。

原始 4.13 类型导出已完成：[67 项合同记录](batches/calculation-source-4.13-contracts.json)。跨版本合同独立复核仍待完成。
