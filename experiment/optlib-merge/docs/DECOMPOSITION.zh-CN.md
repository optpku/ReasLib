# 原始声明的拆分、归并与 multibook 合库设计

状态：共265设计单元，263已验收；447来源完成全部gate，其余按账本状态继续。
唯一工作分支为 `optlib-merge`。

## 三种不同的单位

1. **来源记录**：现有 815 项 ID 保持不变，包括 695 项 theorem/lemma 候选。
   它回答“原来的结论或定义有没有被完整处理”。拆分不能删掉父项或修改其冻结陈述。
2. **入库设计单元**：一个可复用的数学概念、接口、表示桥接或来源适配职责。
   一个原声明可以关联多个单元，多个原声明也可以共享同一个单元。
3. **实际声明与 proof unit**：接口冻结后才有确切的 Lean 完整类型、限定名和 owner。
   一个设计单元可以复用零个新声明，也可以需要多个定义与定理；每项未完成的 Prop
   证明义务再对应 M2F manifest 中的精确 proof unit。数据定义不能靠 proof unit 占位。

`MERGE_LIST.md` 继续作为用户的总入口；`MERGE_UNITS.md` 展示下层单元和来源关联。
权威状态分别保存在 `merge-list.json` 与 `integration-units.json`，可重复生成两份清单。
设计单元数、实际新声明数、proof unit 数和已恢复的原结论数分别报告。
归并前后的 theorem/lemma 数量、多对一组和拆分情况见 [MERGE_STATISTICS.md](../MERGE_STATISTICS.md)；
每组有稳定来源 ID、目标接口、归并理由与恢复证据，不能将单纯改名或共享证明步骤计为定理数量减少。

## 什么时候拆分

- 原 class/structure 将数据、性质、算法更新、参数区间与初值捆绑：按数学职责分离。
- 定理证明内部包含可独立复用的一步估计、势函数差、求和或表示变换：先查 canonical
  结果，必要时抽出共享接口，最终定理只负责组合。
- 一个 theorem 给出多个可分别使用的结论或 iff：可以提供方向引理与组合定理，但先查
  现有接口；不能把每个 conjunction、每个 `have` 机械变成公开声明。
- 多个来源只是同一数学结果的索引、表示或常数特化：共享一个 core，通过来源桥接逐项
  恢复，而不是复制多个只改名字的 theorem。
- 一次性算式辅助、tactic 中间步保持 private/local；存在证明债务不自动赋予公共 API
  地位。拆分是职责分离，不等于一个单元一个文件。

一般化与 source recovery 相互约束。不得为了适配统一接口额外假设原命题没有的条件，
也不得删去会改变数学含义的条件。每次变化记录新旧接口关系和实际 downstream use case。

## 第一批具体例子

### GD 类：数据与假设分离

`GradientDescent` 和 `Gradient_Descent_fix_stepsize` 同时含轨道、步长、梯度证据、
Lipschitz 常数、正值条件和初值。拟分为：

- `GD-ORBIT`：显式轨道与更新关系，固定步长是常序列特化；
- `GD-REGULARITY`：已有 HasGradientAt/LipschitzWith 等条件；
- `GD-STEPS`：各定理实际需要的步长/常数限制；
- `GD-SOURCE-ADAPTER`：把旧规格映射到显式接口，恢复旧 class 的字段含义及固定到可变
  步长的适配。此层不能被公共 core import。

这不要求新建四个 structure 或四个文件。假设能直接传参就直接使用已有谓词；既有
迭代 API 足够时也不新增轨道定义。

### GD 收敛：先抽出证明中的数学结构

`gradient_method` 内部已有 `mono` 与 `sum_prop`。拟将单步下降、比较点势差、通用
望远镜求和、单调序列平均界与最终 O(1/k) 分开审查。`convex_lipschitz` 的真实类型没有
凸性假设，不能按旧名字把凸性加回去。`point_descent_for_convex` 内部还有点级估计，
应先独立于轨道，再沿轨道使用。

`mono_sum_prop_primal`、`mono_sum_prop_primal'` 与 `mono_sum_prop` 有共同数学核心，
但索引不同；规划共享 `SEQ-AVERAGE` 不等于已经证明三个原式彼此可替换。

### 光滑性：核心与表示桥接分离

`lipschitz_continuous_upper_bound` 是连续线性泛函导数版，
`lipschitz_continuos_upper_bound'` 是内积梯度版。拟共享导数上界与一个薄梯度桥接。
公共 owner 首先对照 mathlib 和当前 Beck 内容；不能仅因拆分设计就新增平行 smoothness。

### ADMM/BCD：先审查语义，再拆接口

ADMM 问题数据、正则性、增广 Lagrangian、子问题求解、乘子更新、KKT 关系可以分开。
BCD 的 ProblemData 与 BCD 轨道也应分离，第二块使用 `x(k+1)` 的更新顺序必须保留。
统一 prox 与 block-gradient 是需要另行核实的外部前置项，当前 20 单元图不是完整 DAG。

原 ADMM `OptProblem.nonempty` 要求可行点同时在整个乘积空间全局最优；这比一般约束
最优性强，拆分不能无声换成较弱的规格。更值得注意的是
`Admm_sub_Isunique` 实际定义为 `∃ y, IsMinOn f univ y → x = y`，取 `y=x` 就能满足，
所以不能把字段名当作通常的唯一极小点性质。应先核对调用和原始意图，把规格纠错与
语义保持的整合分开记录；未解决前不批准 canonical uniqueness 对应关系。

## 按固定 multibook 提示词组织工作

参考 `imathwy/M2F@35565ffb95dcd0c4ead20bc5b602c38488365bd2` 的实际提示词与合同，
没有假设仓库里存在一个独立的 merge skill 安装包：

- [decision_ladder.md](https://github.com/imathwy/M2F/blob/35565ffb95dcd0c4ead20bc5b602c38488365bd2/prompts/library_integration/kernel/decision_ladder.md)
- [canonical_migration.md](https://github.com/imathwy/M2F/blob/35565ffb95dcd0c4ead20bc5b602c38488365bd2/prompts/library_integration/cards/core/canonical_migration.md)
- [Agent P 规划与审核](https://github.com/imathwy/M2F/blob/35565ffb95dcd0c4ead20bc5b602c38488365bd2/prompts/library_integration/roles/agent_p_planner.core.txt)
- [manifest_contract.md](https://github.com/imathwy/M2F/blob/35565ffb95dcd0c4ead20bc5b602c38488365bd2/prompts/library_integration/kernel/manifest_contract.md)

### 规划关卡

读取实际 binder、结论和证明，搜索项目/mathlib，给每个相关来源声明恰好一个处理决定。
同时决定 core/source/helper、Prop/data、显式/class、bundled/unbundled，说明拆分理由、
最小闭包与每个 source recovery 的组合关系。必要时给新公共 object 配置最小可用 API。

设计单元的 `proposed` 状态仅表示方案。完成 canonical 搜索、完整类型及依赖审查后，
才能冻结接口、具体 owner 路径、来源映射、实际 proof units 与累计 write-set。

### 实现与修复关卡

在隔离候选中按依赖推进，保留可用的旧证明，移动或改写为统一接口。核心不能依赖来源
恢复层。编译修复不能为了过关改变语义或自行扩大 write-set；设计变化应回到规划，
提高 plan_version，重新冻结并重新检查消费者。

这里描述的是可映射到 multibook 角色的工作职责，并不表示已经启动这些 agent 或部署
了 scheduler。Calculation/Lemmas 的 14 个单元已有实际 Lean 实现与验收证据；其余内容按清单状态处理。

### 证据与独立审核关卡

实际 owner、完整类型、diff、编译结果、确定性 gate 与来源恢复证书是批准依据。
不能从实现者总结、文件数量、单元完成率或局部 `#check` 判断原项完成。manifest 保留
稳定 proof-unit ID、owner、依赖、状态和文件摘要，禁止把未完成的具体数据当证明债务。

multibook 的 proof-unit dependencies 只列该计划内待完成的 proof units。我们设计图中的
`statement_dependencies`/`proof_dependencies` 是更粗的概念依赖，不能直接复制为引擎
response；最终需要适配成确切声明与引擎 schema。原 action 的唯一性也不等于源与目标
一对一：同一个 source action 可以涉及多个目标声明及 proof units。

多来源共享同一 core 时，先选择一个受控迁移负责发布 owner，再让后续来源复用最新
owner。不要并发各造一套同义定义。跨来源的原子事务必须由适配器显式声明完整权威输入
和 write-set；不能假设原单 item schema 自动授权任意文件编辑。

## 原结论什么时候可以打勾

同时满足：

1. 原始完整合同已核对；拆分映射已冻结，或明确审查为无需拆分。
2. 所需入库单元及其依赖均已验收，目标提交和正式接口有记录。
3. 使用最终 API 组合恢复冻结的原结论，假设不被加强，常数、索引和表示保持正确。
4. 原项五项 gate 全通过并有证据：source contract、proof、source recovery、consumer
   regression、axiom audit。

原项只有一条主状态；下层增加 20 个单元不会把原项总数变成 835。某单元已被另一个
来源实现可减少后续工作量，但不会免去当前来源的独立恢复。源码中本来正确的一次性
辅助无需强制抽象；可以审查后标为 `not_needed` 并沿直接整合路径验收。

校验器会拒绝丢失/重复的来源 ID、单向映射、未知依赖、循环单元依赖，以及子单元未
完成却把原项标为 merged。它只校验记录一致性，不执行 Lean，不验证证据内容真伪，
也不自动将任何状态提升为已验收。

原始 4.13 类型导出已完成：[67 项合同记录](batches/calculation-source-4.13-contracts.json)。跨版本合同独立复核已通过；见 [最新审查](batches/calculation-lemmas-independent-contract-review.json)。
