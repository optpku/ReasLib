# Optlib → ReasLib：声明与数学接口整合计划

状态：本地实施中。已合入 main 194658f；Calculation 67 项由 50 条新增及 3 条既有公共接口承接并进入验收，当前 278 个核心模块及入口的记录一致。
详见 [最新进度](batches/PROGRESS_2026-10-21.zh-CN.md)。
唯一工作分支：`optlib-merge`。本文及 inventory 不构成合库验收。

用户明确约束：本任务的全部编辑、提交和推送只允许发生在 `optlib-merge`；操作前核对
当前分支。不得修改、推送、合入、重命名或删除 `main` 及任何其他分支。其他分支仅可
只读参考。除非用户另行明确要求，不新建其他工作分支，不向其他分支发起或合并 PR。
此前的准备提交已作为本分支起点保留。2026-10-20 用户更正拼写，将 `optliib-merge`
改为 `optlib-merge`，并明确授权删除先前的 `codex/optlib-integration` 分支。

逐项进度入口：[Optlib 合并清单](../MERGE_LIST.md)。权威账本为
[`merge-list.json`](merge-list.json)，记录每个来源声明的处理状态、目标接口与验收证据。
清单中“已合并”只表示验收完成，扫描、设计和部分移植均不计入完成。

## 目标与固定输入

将 Optlib 的数学内容和已有证明，按合理的数学抽象与依赖关系融入统一的 ReasLib。
每个原始声明都必须有可核验的归宿，但不要求产生一个同名公共声明。
公共接口属于数学 owner；`Optlib.*` 的旧目录和算法 class 不作为目标架构约束。

| 对象 | 本次固定快照 |
| --- | --- |
| 来源 | `optsuite/optlib`，`main`，`5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3` |
| 来源 Lean | `leanprover/lean4:v4.13.0` |
| 来源 mathlib | `d7317655e2826dc1f1de9a0c138db2775c4bb841` |
| 历史准备基线 | `optpku/ReasLib`，`main`，`9dea79d57858e3a2083a71eb9e32b2a19d2de78c` |
| 本轮 main | `194658f0b802b35782f222bee491e4cf73925b4f`，合入本地 `575db7b` |
| 目标 Lean | `leanprover/lean4:v4.30.0` |
| 目标 mathlib | `c5ea00351c28e24afc9f0f84379aa41082b1188f` |
| 参考规则 | `imathwy/M2F`，`codex/reaslib-multibook-dashboard`，`35565ffb95dcd0c4ead20bc5b602c38488365bd2` |

参考规则是设计输入，不代表本次已部署 M2F。ReasLib 各历史批次记录的执行引擎版本
继续保留；正式运行前应明确选用的引擎提交及输入适配器版本，不能把两个版本混记。
Optlib 的 Apache-2.0 许可与作者信息应在实际导入代码时保留，并补充 NOTICE 来源记录。

静态扫描覆盖 42 个来源 Lean 文件（41 个 `Optlib/` 文件和根 `Optlib.lean`），
17,258 行，识别 815 个声明候选：695 个 theorem/lemma、93 个 def、14 个 class、
6 个 structure、7 个 instance。候选不含自动生成字段/构造器等；这不是精确的 elaborated
声明总数，更不是新增公共定理数。去除注释与字符串后未扫描到 `sorry`、`sorryAx`、
`admit`、`axiom` token；尚未据此证明来源库编译通过或没有传递性证明债务。

历史目标基线有 42 个 `ReasLib/` Lean 文件；最新 main 有 274 个，加上 Add/SMul/Mul/Comp 后为 278 个；README 中 22 模块/300 项的统计描述的是
历史验收快照。回归范围必须以当前固定提交及 `experiment/full-books/` 后续记录为准。

## 与 M2F 规则的关系

采用其数学 owner、先查 canonical reuse、最小依赖闭包、core/source/helper 分层、
representation 审查、冻结 write-set、隔离候选、串行发布和 provenance 规则。
参考文件：

- [Library Integration 中文规则](https://github.com/imathwy/M2F/blob/35565ffb95dcd0c4ead20bc5b602c38488365bd2/prompts/library_integration/LIBRARY_INTEGRATION_PROMPT.zh-CN.md)
- [逐声明决策顺序](https://github.com/imathwy/M2F/blob/35565ffb95dcd0c4ead20bc5b602c38488365bd2/prompts/library_integration/kernel/decision_ladder.md)
- [运行与验收边界](https://github.com/imathwy/M2F/blob/35565ffb95dcd0c4ead20bc5b602c38488365bd2/docs/MULTIBOOK.md)

需要针对本任务调整两点：

1. 输入是有现成证明的库，不重新生成 statement，也不丢弃已有 proof term。
   原始陈述和证明是输入证据；API 可在语义保持的前提下重设计。
2. M2F 的 proof 前候选允许登记 Prop 证明债务；本分支的正式公共成果要求完整证明。
   如果引擎暂存 provisional 候选，它们必须只留在隔离工作区，并明确标记未验收。
   M2F integration success 只是中间状态，必须再通过 proof、source recovery、回归和
   axiom audit，才可发布到本分支的公共 Lean 内容。

仓库 `AGENTS.md` 继续适用：不运行 `lake build`，使用 `lake env lean` 按依赖顺序检查；
不改动独立 Lebl 项目。已串行运行 Lean/Lake 环境检查；没有启动 M2F 调度器。

## 已确认的接口交叉点

以下是源码审阅支持的设计起点，尚未编译证明其完全等价。

| Optlib 内容 | 目标已有内容/应审查的 owner | 合并方向 |
| --- | --- | --- |
| `Differential/Calculation.lean` | 固定 mathlib 的 `Analysis/Calculus/Gradient/Basic.lean` 等梯度模块 | 逐项核查精确类型；已有 `HasGradientAt`、`gradient_eq` 等，不重复定义基础概念；其他计算规则仍需查证 |
| `Convex_first_order_condition` 及变体 | mathlib 凸分析及 Beck Chap04/Chap05 | 先对比 Fréchet derivative 版本；内积梯度版本由明确桥接导出 |
| `lipschitz_continuous_upper_bound`、`lipschitz_continuos_upper_bound'` | Beck `Chap05/Definition_5_1.lean`、`Theorem_5_8.lean` | 前者已有 `fderiv` + `LipschitzOnWith` smoothness，后者已有 quadratic upper model/cocoercivity 关系；确定最小共同核心，补充缺失结果 |
| GD 中 `mono_sum_prop*` | mathlib Finset/Antitone 与一般序列结果 | 脱离优化和范数结构；仅缺失内容进入一般模块；不因旧文件含 GD 就放入算法 owner |
| `GradientDescent`、`Gradient_Descent_fix_stepsize` | 现有 `ReasLib/Analysis/Optimization/NonEuclideanGradientMethod.lean` 提供显式轨道的参考，但不是已证实等价的 GD owner | 以显式序列/步长/更新关系为主，正则性和步长条件作为定理假设；多条轨道不依赖一个隐式全局 class |
| `prox_prop`、`prox_set`、`prox_point` | mathlib `IsMinOn`、`ReasLib/Order/Minimizer.lean`、Beck prox 内容 | 原 `prox_prop` 已直接使用 `IsMinOn`；先复用，不把“重写成 IsMinOn”算新抽象；关系/解集/选择及唯一性分层 |
| `Banach_HasSubgradientAt` 与 `HasSubgradientAt` | 连续对偶、内积配对与现有凸分析 | 明确从向量到连续线性泛函的方向；反向 Riesz 表示需要的条件独立证明，不笼统加/删完备性 |
| 凸共轭/对偶主题 | `ReasLib/Analysis/Convex/Conjugate.lean` 使用 `EReal` 与代数对偶 | 连续对偶到代数对偶、实值到扩展实值使用显式转换；不把不同表示未经证明地视作同一接口 |

Beck 文件中存在某个声明，不等于它已经是合适的共享 owner。若需要复用其中核心，应先
迁移到 `ReasLib/`，同时更新最小直接消费者并验证；公共 core 不能 import `Books.*`。
不能新建第二套 smoothness/prox API，只为避开这个迁移步骤。

## 执行顺序

### A. 建立可审计输入和真实依赖（正式迁移的前置关卡）

- 在隔离的 Lean 4.13 环境，按原 imports 闭包验证来源；记录失败而非删除失败条目。
- 导出 Lean elaborator 环境中的完整限定名、universes、所有隐式/显式 binder、section
  variables、typeclass 参数、完整类型、定义值或证明引用、attributes、notation/instance
  影响及来源 SHA。源码 proof 仍保持可读取，不仅保存 theorem 头一行。
- 冻结原始合同。跨版本端口另外保存到 4.30 的 source specification，并记录类型运输；
  不能用修改后的新陈述反过来覆盖原合同。旧/新环境不能直接互相 import `.olean`。
- 分开构造陈述依赖与证明依赖，补充 elaboration/实例/自动化的环境依赖。
  `[simp]`、instance 优先级、scoped notation 也要进入迁移审查。
- 文件 import 图只用于来源准备。执行调度使用声明图；真正互递归的声明先折叠为 SCC
  作为原子单元，宏生成及附属声明绑定到所属单元。发生新抽象时重建依赖。
- 对当前 ReasLib 基线生成可重复的受影响消费者清单和证明依赖摘要；旧验收记录只作历史
  证据，不能代替对本次源文件状态的重新检查。

本目录 `source-inventory.json` 是上述步骤的词法起点；null 的类型和依赖字段刻意不填，
不得将文件 import frontier 或 token 名称误作已 elaborated 的声明依赖与身份。

### B. 在依赖就绪的数学单元上做决策

每个来源声明选择且记录一个主决定：

| 决定 | 验收所需结果 |
| --- | --- |
| `reuse_existing` | 精确 canonical owner、完整类型对照和 source recovery certificate |
| `extend_existing` | 在既有数学 owner 上补充缺失定理，不制造重复定义 |
| `promote_or_abstract` | 最小复用闭包、新接口及 companion API、所有来源表示桥接 |
| `keep_source` | 有真实原文含义的特例/展示桥接，仅留在来源层 |
| `keep_local` | 单次证明辅助保持 private 或测试内局部，不充塞共享库 |
| `remove` | 有“不再需要”的理由和消费者检查；旧公共结论仍须有覆盖映射 |

这是本任务的决策分类，不是直接可送入 M2F 的 response schema。适配器需映射到引擎已有
action，并把 extend/abstract 的具体操作保留在设计记录中。

抽象审查分别考虑 Prop/data、显式参数/typeclass、bundled/unbundled。泛化由已验证数学
语义或真实消费者推动，不预造 IsFoo/Foo/FooClass 全套层级。使用数学 owner 的最窄稳定
模块；路径和新名字在审查后冻结，而不是一开始把 Optlib 路径逐项改成 ReasLib。
NNReal 常数、正值/非负值、定义域内/全局条件以及零步/零常数边界逐项明确。

### C. 实现、恢复、发布

`unreviewed → specified → planned → implemented → proved → recovered → regression_passed → accepted`

任一步失败都保留同一 source identity 和失败理由。证明状态与整合状态分别记录，不能用
部分 statement 迁移冒充已接受数学内容。首次执行用一个受控 controller 顺序推进；只有
接口冻结、依赖满足且 write-set 不冲突的单元才允许在后续批次并行候选，发布始终串行。

原证明先作为移植资源，能调整调用就调整；能由目标已有结果推出就复用；确需重证则在
同一单元完成。接受结果的传递依赖不得指向旧 Optlib theorem、旧版本构建或未完成候选。

## 批次与第一条依赖链

1. **B0：输入验证与 owner 地图。**精确导出、版本桥接、canonical 查重、冻结来源合同和
   当前目标回归基线。交付“知道有哪些声明、依赖什么、准备如何归并”，验收数仍为零。
2. **B1：一条完整 GD 链。**梯度计算缺口 → 凸函数一阶条件 → smoothness 上界 → 一步
   下降/势函数估计 → 单调序列求和 → 固定步长 O(1/k)。目标包含原 GD 文件中每一候选的
   处理/恢复；优先显式序列 API，不照搬两个算法 class。
3. **B2：强凸、次梯度与 prox 基础。**强凸 GD 可在所需 B1 基础完成后先行；次梯度、
   prox 的相互先后以实际声明依赖为准。与 Beck 表示的桥接是本批的显式工作项。
4. **B3：prox-gradient、Nesterov、LASSO。**复用同一 smoothness/prox/序列估计核心，
   分离轨道更新、估计序列与具体步长策略，不重建平行定义体系。
5. **B4：约束最优性、对偶、KL、BCD、ADMM 等。**这些是剩余专题，不强行排成一条
   线：依赖已满足的分支可提早进入 frontier，所有原声明一直留在总清单中。

静态来源图显示 GD 入口的 Optlib 文件闭包仅六个文件、141 个词法声明候选：
`Differential/Calculation`、`Differential/Lemmas`、`Convex/ConvexFunction`、
`Optimality/OptimalityConditionOfUnconstrainedProblem`、`Function/Lsmooth`、
`Algorithm/GD/GradientDescent`。这是来源准备范围的上界线索；不能据此要求先搬完 141
个候选。B1 从实际所需声明中选取最小闭包，发现目标已有结果后应删掉多余迁移依赖。

B1 的结束标准：新的公共 API 已完整证明并可直接 import；来源的 `gradient_method`、
`point_descent_for_convex`、`convex_lipschitz` 及相关基础结果从最终 API 恢复；两个旧
算法 class 的数据通过明确适配/实例化保持其原始结论含义；一般求和结论独立于算法。
同时使用一个既有 Beck 消费者和一个独立的显式 GD 序列检查接口可用性。

## 每个单元的记录合同

采用独立的 `experiment/optlib-merge/docs/` 和后续证据目录，不重写旧教材批次账本。
实际接受记录至少包含：

```text
source_identity = repo + commit + path + elaborated_name + source hash
source_kind = library
source_contract = universes + full type + context/attributes + source proof reference
target_baseline = ReasLib commit + Lean version + mathlib commit
statement_dependencies / proof_dependencies / elaboration_dependencies
decision + canonical search evidence + abstraction rationale
target_owners + representation maps + frozen cumulative write_set
proof_units + proof_status + transitive axiom report
recovery_certificate + recovered source contract hash
compiled module hashes + affected consumers + regression results
manifest/receipt + target publication commit + acceptance status
```

声明改名、拆分、多对一合并时，来源 ID 不变；细分 target proof units 与来源覆盖关系。
private helper 的处置也要记录。计数分别报告来源覆盖、复用、公共新增、重构、恢复和
已接受，不用“一千行搬完”或“815 个新定理”作为进度。

## Source recovery 必须证明什么

- 定理：在冻结的原始假设下，从最终目标接口推出完整的原始结论；新接口若需要更强
  条件，必须从原始假设证明那些条件，否则恢复失败。
- 定义：证明类型正确的相等/外延相等或明确的结构等价，并证明使用它的运算和性质如何
  运输；Prop 可用 iff。不要为恢复方便偷偷加强源定义。
- 版本桥接：单独核查旧版本定义与 4.30 source specification 的数学一致性。编译恢复
  文件只能证明新环境中的蕴含，不能自动证明两版本表达的语义完全一致。
- 恢复证书可带来源合同所需的定义规格/表示适配，但不能 import 原 theorem 的证明，
  更不能把旧结论作为假设。公共 core → recovery 是单向依赖；core 不能 import recovery。
  单纯 `#check` 名称或把新定理抄成 recovery statement 均不足以证明原声明被恢复。
- 已有消费者：包含受影响 Books 模块和 ReasLib 模块；精确的定义替换必须同时迁移最小
  直接消费者闭包，不能留两个数学等价但互不兼容的公共 owner。

## 批次验收关卡

1. 所有目标 owner、来源恢复证书、必要 imports 和直接消费者在固定 4.30 环境编译通过；
   依赖预热串行，逐模块 `lake env lean <path>`，不运行 `lake build`。
2. 检查可见性和新 `module`/`public import` 风格；普通消费者能使用 API；公共库不依赖
   `Optlib.*`、来源适配层或 `Books.*`，无 import/声明循环，无 orphan module。
3. 通过 kernel 层面的传递 axiom 检查；接受项不依赖 sorry/sorryAx/admit 或新自定义
   axiom。允许集合遵循现有标准 `propext`、`Classical.choice`、`Quot.sound`；非计算的
   标准 choice 与用空壳伪造缺失数据区分审查。
4. 覆盖清单中每项都匹配冻结 source contract 与完整 recovery；独立复核 binder、
   conclusion、表示转换、边界条件，不只看注释和编译退出码。
5. 每批检查受影响消费者、混合导入、instances/simp/notation 兼容性；共享定义变动后
   重算受影响闭包及证据摘要。里程碑前对既有已接受单元的依赖闭包做完整串行回归。
   基线本身的失败单列报告，不伪称回归通过，也不悄悄移除失败消费者。
6. 所有 gate 和 provenance/receipt 的源文件摘要一致后才发布；提交之后旧摘要失效时
   重新验证，不手改 receipt 冒充当前证据。

## 本次已完成与下一步

已完成：后台读取和固定快照、局部接口交叉检查、创建工作分支、42 文件/815 候选静态
inventory、来源文件 SHA 与 imports frontier、上述执行与验收计划。

Calculation 已在原 4.13 环境编译，67 项完整类型已导出。尚未完成：其他来源文件的 4.13
编译、其余来源的 Lean 完整类型、完整声明 DAG、跨版本合同独立复核、
整库移植和最终数学单元验收。本批已补齐全部 67 项的 4.30 证明、目标版本来源恢复、
核心记录核对及公理审计；推进来源合同复核，并进入 Differential/Lemmas。
详见 [最新进度](batches/PROGRESS_CALCULATION_COMPLETE.zh-CN.md) 与 [归并统计](../MERGE_STATISTICS.md)。

重新生成准备清单（在 ReasLib 根目录，来源须是固定且干净的 Optlib checkout）：

```sh
python3 experiment/optlib-merge/tools/scan_source.py /path/to/optlib
```


## 声明粒度调整

原声明覆盖清单保持不变。复合算法类、内部可复用估计和表示桥接可以拆分；多个来源
也可以共享同一 core。具体规则与首批 GD/ADMM/BCD 案例见
[拆分设计](DECOMPOSITION.zh-CN.md)，下层进度见 [入库单元清单](../MERGE_UNITS.md)。
首轮为 19 项来源记录拟定 20 个概念单元；当前共 25 个单元，Calculation 的 5 个已冻结并实现、验收中，最终来源验收数仍为零。


## 本地优先实施顺序

用户要求暂时只在桌面仓库本地工作，不推送远端。完整来源拓扑顺序见
[MERGE_ORDER.md](../MERGE_ORDER.md)；优先主线从 Calculation 开始。
首批 67 项的源码合同、底层 canonical 核查、拟定 owner 和恢复路线见
[Calculation 方案](CALCULATION.zh-CN.md)及[逐项表](CALCULATION_DECLARATIONS.md)。
Calculation 的 5 个设计单元全部为 verifying，67 个原式均有目标版本恢复证书；最终合同验收仍为 0。
