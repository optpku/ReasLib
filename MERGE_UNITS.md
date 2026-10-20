# Optlib 入库单元与拆分清单

> 当前全部是待审查的接口提案，没有新增或验收 Lean 数学声明。

原声明清单保留 [815 项来源记录](MERGE_LIST.md)。下表是多对多设计图，不是新增定理数量，
也不是 M2F 的最终 proof-unit manifest。数学主题内的职责可分离，不意味着每条引理新建文件。

本图尚未覆盖完整外部前置项（例如 canonical owner、prox、实例与表示桥接），不能直接作为可执行调度队列。

规则与案例：[拆分设计](docs/optlib-integration/DECOMPOSITION.zh-CN.md)。

| 单元 | 数学职责 | 来源记录 | 陈述依赖 | 证明依赖 | 状态 |
| --- | --- | --- | --- | --- | --- |
| [GD-ORBIT](#unit-gd-orbit) | 显式 GD 轨道及更新关系 | OPTLIB-0296, OPTLIB-0297, OPTLIB-0298, OPTLIB-0302 | — | — | 拟定 |
| [GD-REGULARITY](#unit-gd-regularity) | 目标函数与梯度的正则性假设 | OPTLIB-0296, OPTLIB-0297, OPTLIB-0300, OPTLIB-0302 | — | — | 拟定 |
| [GD-STEPS](#unit-gd-steps) | 步长与光滑常数条件 | OPTLIB-0296, OPTLIB-0297, OPTLIB-0300, OPTLIB-0301, OPTLIB-0302 | — | — | 拟定 |
| [GD-SOURCE-ADAPTER](#unit-gd-source-adapter) | 旧 GD 数据接口的来源恢复适配 | OPTLIB-0296, OPTLIB-0297, OPTLIB-0298, OPTLIB-0301, OPTLIB-0302 | GD-ORBIT, GD-REGULARITY, GD-STEPS | — | 拟定 |
| [SEQ-AVERAGE](#unit-seq-average) | 单调实序列的有限平均估计 | OPTLIB-0293, OPTLIB-0294, OPTLIB-0295, OPTLIB-0302 | — | — | 拟定 |
| [CONVEX-FIRST-ORDER](#unit-convex-first-order) | 凸函数的一阶支撑估计 | OPTLIB-0299, OPTLIB-0301 | — | — | 拟定 |
| [SMOOTH-DERIV-UPPER](#unit-smooth-deriv-upper) | Fréchet 导数形式的光滑二次上界 | OPTLIB-0695, OPTLIB-0697 | — | — | 拟定 |
| [SMOOTH-GRAD-UPPER](#unit-smooth-grad-upper) | 内积梯度形式的光滑上界桥接 | OPTLIB-0697, OPTLIB-0300 | — | SMOOTH-DERIV-UPPER | 拟定 |
| [GD-DESCENT](#unit-gd-descent) | 无凸性要求的单步下降估计 | OPTLIB-0300, OPTLIB-0302 | — | SMOOTH-GRAD-UPPER, GD-STEPS | 拟定 |
| [GD-POTENTIAL](#unit-gd-potential) | 比较点形式的一步势函数不等式 | OPTLIB-0301, OPTLIB-0302 | — | GD-DESCENT, CONVEX-FIRST-ORDER | 拟定 |
| [SEQ-TELESCOPE](#unit-seq-telescope) | 势差控制的有限累积估计 | OPTLIB-0302 | — | — | 拟定 |
| [GD-RATE](#unit-gd-rate) | 由统一接口导出固定步长 O(1/k) | OPTLIB-0302 | GD-ORBIT | GD-POTENTIAL, GD-DESCENT, SEQ-TELESCOPE, SEQ-AVERAGE | 拟定 |
| [ADMM-DATA](#unit-admm-data) | 约束优化问题的显式数据 | OPTLIB-0100, OPTLIB-0102, OPTLIB-0103, OPTLIB-0104 | — | — | 拟定 |
| [ADMM-REGULARITY](#unit-admm-regularity) | ADMM 问题假设与解存在条件 | OPTLIB-0100, OPTLIB-0103 | ADMM-DATA | — | 拟定 |
| [ADMM-LAGRANGIAN](#unit-admm-lagrangian) | 增广 Lagrangian 的独立函数接口 | OPTLIB-0102, OPTLIB-0103 | ADMM-DATA | — | 拟定 |
| [ADMM-ORBIT](#unit-admm-orbit) | ADMM 原始变量与乘子更新关系 | OPTLIB-0103 | ADMM-LAGRANGIAN | — | 拟定 |
| [ADMM-SUBPROBLEM-CONTRACT](#unit-admm-subproblem-contract) | 子问题唯一性规格的语义审查 | OPTLIB-0101, OPTLIB-0103 | — | — | 拟定 |
| [ADMM-KKT](#unit-admm-kkt) | 显式问题数据上的 KKT 关系 | OPTLIB-0104 | ADMM-DATA | — | 拟定 |
| [BCD-REGULARITY](#unit-bcd-regularity) | 分块目标函数的正则性假设 | OPTLIB-0278, OPTLIB-0279 | — | — | 拟定 |
| [BCD-ORBIT](#unit-bcd-orbit) | BCD 两块更新与初值 | OPTLIB-0279 | — | — | 拟定 |

<a id="unit-gd-orbit"></a>

## GD-ORBIT · 显式 GD 轨道及更新关系

- 性质：data_and_relation；接口：draft；状态：拟定。
- 预期边界：显式给出 x : ℕ → E、a : ℕ → ℝ、g : E → E；更新为 x(k+1)=x(k)-a(k) • g(x(k))。初值作为独立等式，固定步长是 a(k)=a 的特例。
- Owner 方向（未冻结）：优先复用迭代/序列 API；确需新 owner 时放 ReasLib/Analysis/Optimization 的窄主题模块。
- 拆分依据：两个 class 的轨道、步长数据与正则性可独立使用；多条轨道应显式传递。
- 语义审查重点：更新关系所需的代数结构与分析定理所需的内积/完备性分开；不用新 class 隐藏 competing trajectory。


<a id="unit-gd-regularity"></a>

## GD-REGULARITY · 目标函数与梯度的正则性假设

- 性质：assumption_surface；接口：draft；状态：拟定。
- 预期边界：把 HasGradientAt 与 LipschitzWith 的已存在谓词作为显式假设；与 fderiv 表示的关系通过受检桥接表达。
- Owner 方向（未冻结）：Mathlib 既有 owner 优先；核对 Beck smoothness 后决定是否提升共同核心，不强制新增包装。
- 拆分依据：梯度下降轨道可在不同目标函数假设下复用，单步下降并不需要凸性。
- 语义审查重点：审查 NNReal/ℝ 常数、全局/局部条件、给定梯度/规范 gradient 之间的等价条件。


<a id="unit-gd-steps"></a>

## GD-STEPS · 步长与光滑常数条件

- 性质：assumption_surface；接口：draft；状态：拟定。
- 预期边界：分别记录正步长、常步长特化与 a ≤ 1/L 等条件；按每条定理实际使用的条件传参。
- Owner 方向（未冻结）：普通实数不等式与既有序理论 API；没有复用需求不新建 StepSize 层级。
- 拆分依据：轨道的定义、可接受步长和 O(1/k) 结论的条件不同。
- 语义审查重点：不能把正值与非负值互换；倒数重写必须显式核查 L>0、a>0 和索引边界。


<a id="unit-gd-source-adapter"></a>

## GD-SOURCE-ADAPTER · 旧 GD 数据接口的来源恢复适配

- 性质：source_recovery_bridge；接口：draft；状态：拟定。
- 预期边界：从旧两个 class 的冻结规格提取显式数据和假设；固定步长到变步长的旧 instance 由常序列特化恢复。
- Owner 方向（未冻结）：来源恢复层，不能作为公共 ReasLib core 的依赖。
- 拆分依据：保留原声明的可核验归宿，同时不把原 class 组织强加给公共库。
- 语义审查重点：适配只含数据规格和显式转换，不 import 旧定理证明；需要核对双方的构造与所有字段，不只恢复一个最终定理。


<a id="unit-seq-average"></a>

## SEQ-AVERAGE · 单调实序列的有限平均估计

- 性质：shared_lemma_family；接口：draft；状态：拟定。
- 预期边界：以实序列和 Antitone/相邻项单调条件表述末项与有限和/平均的关系；原三条索引变体通过特化恢复。
- Owner 方向（未冻结）：先搜索 Mathlib Finset/Order；缺失内容进入一般序列/有限和 owner，不依赖 GD 或范数空间。
- 拆分依据：三个旧 helper 有共同核心，可多对一复用，不需逐条保留重复公共名字。
- 语义审查重点：原 primal/primal' 的 n+2 与末项 n+1 索引不同；必须分别证明恢复，不能按名称或相似外形合并。


<a id="unit-convex-first-order"></a>

## CONVEX-FIRST-ORDER · 凸函数的一阶支撑估计

- 性质：shared_theorem；接口：draft；状态：拟定。
- 预期边界：复用或补充凸函数的一阶下界；GD 文件中的换号版本作为特化恢复。
- Owner 方向（未冻结）：Mathlib 凸分析及当前 Beck 一阶条件的共同数学 owner。
- 拆分依据：凸性结果应独立于算法轨道。
- 语义审查重点：实际 ConvexOn 定义域、可微性、对偶配对与 inner 次序必须一致。


<a id="unit-smooth-deriv-upper"></a>

## SMOOTH-DERIV-UPPER · Fréchet 导数形式的光滑二次上界

- 性质：shared_theorem；接口：draft；状态：拟定。
- 预期边界：在原 HasFDerivAt 与 LipschitzWith 条件下给出二次上界；对比已有 Beck owner，再决定最小一般化。
- Owner 方向（未冻结）：数学 owner 为 smoothness/微积分，不是 GD；先查现有 Mathlib 与 Beck 接口。
- 拆分依据：源文件已经同时包含连续线性泛函版与梯度版，应共享分析核心。
- 语义审查重点：原 Banach 型陈述与 Hilbert 梯度陈述的假设不能混在一起；一般定义域版本必须另验。


<a id="unit-smooth-grad-upper"></a>

## SMOOTH-GRAD-UPPER · 内积梯度形式的光滑上界桥接

- 性质：representation_bridge；接口：draft；状态：拟定。
- 预期边界：从受检的导数上界和 HasGradientAt 配对推出内积形式，尽量复用 Mathlib 梯度桥接。
- Owner 方向（未冻结）：与 smoothness 核心相同主题的薄 bridge，不复制证明。
- 拆分依据：表示变换与数学上界本体可以分开，供不同算法使用。
- 语义审查重点：检查 Riesz/完备性依赖、inner 参数顺序；不得仅按撇号命名猜测等价。


<a id="unit-gd-descent"></a>

## GD-DESCENT · 无凸性要求的单步下降估计

- 性质：shared_theorem；接口：draft；状态：拟定。
- 预期边界：明确点 x 与一步 x-a • g(x)，证明函数值下降；凸性不加入本条假设。
- Owner 方向（未冻结）：光滑函数下降估计的自然 owner；供 GD 及其他方法复用。
- 拆分依据：原 convex_lipschitz 实际没有 ConvexOn 假设，不能被名字误导。
- 语义审查重点：检查能否给更一般下降系数；若一般化则逐项证明原 a/2 版本可恢复。


<a id="unit-gd-potential"></a>

## GD-POTENTIAL · 比较点形式的一步势函数不等式

- 性质：shared_theorem；接口：draft；状态：拟定。
- 预期边界：先给任意点的一步距离平方差估计，再沿满足更新关系的显式序列实例化。
- Owner 方向（未冻结）：ReasLib 优化中最窄稳定的梯度步 owner，不要求用户构造旧算法 class。
- 拆分依据：原 point_descent_for_convex 的证明内部已有点级估计，可从轨道包装中提取。
- 语义审查重点：保留比较点 xm 的实际假设；不要额外要求原结论没有使用的最优性。


<a id="unit-seq-telescope"></a>

## SEQ-TELESCOPE · 势差控制的有限累积估计

- 性质：shared_lemma_candidate；接口：draft；状态：拟定。
- 预期边界：从逐项 gap(k) ≤ C*(V(k)-V(k+1)) 推出有限和界；优先直接复用 Mathlib 的望远镜求和。
- Owner 方向（未冻结）：一般有限和 owner，或复用既有定理而不新增公开声明。
- 拆分依据：原 gradient_method 内部的 sum_prop 不需要完整 GD 环境。
- 语义审查重点：分离求和恒等式和不等式推论；若只用一次且现有 API 足够，则保持局部，不机械公开。


<a id="unit-gd-rate"></a>

## GD-RATE · 由统一接口导出固定步长 O(1/k)

- 性质：algorithm_theorem；接口：draft；状态：拟定。
- 预期边界：显式轨道、初值、正则性和步长条件推出原第 k+1 点函数值差界，最后单独恢复旧 class 版。
- Owner 方向（未冻结）：ReasLib/Analysis/Optimization 下的 GD 主题 owner。
- 拆分依据：最终算法结论只组合已经验证的核心与一般估计。
- 语义审查重点：常数 1/(2*(k+1)*a)、x0 初值和非负平方项的使用全部与原式对照；core 不依赖 source adapter。


<a id="unit-admm-data"></a>

## ADMM-DATA · 约束优化问题的显式数据

- 性质：data_surface；接口：draft；状态：拟定。
- 预期边界：显式给出 f1、f2、A1、A2、b；先核查已有问题表示，必要时提供普通 structure 和 companion def。
- Owner 方向（未冻结）：约束优化的数学 owner；不以算法实例为问题定义的 owner。
- 拆分依据：原 OptProblem 同时装入数据、凸性、半连续性和强最优性假设。
- 语义审查重点：源 nonempty 同时要求可行与在整个乘积空间全局最优，比仅在约束集上最优更强；不可悄悄替换其规格。


<a id="unit-admm-regularity"></a>

## ADMM-REGULARITY · ADMM 问题假设与解存在条件

- 性质：assumption_surface；接口：draft；状态：拟定。
- 预期边界：凸性、半连续性、解存在条件与问题数据分开，在各定理处按需传入。
- Owner 方向（未冻结）：既有 ConvexOn/LowerSemicontinuous/IsMinOn 等谓词，不预造新 class。
- 拆分依据：同一问题数据可用于不同假设下的结果。
- 语义审查重点：旧非空字段的强条件必须在 source recovery 中完整保留；修改数学命题应单独列为纠错任务。


<a id="unit-admm-lagrangian"></a>

## ADMM-LAGRANGIAN · 增广 Lagrangian 的独立函数接口

- 性质：shared_definition；接口：draft；状态：拟定。
- 预期边界：作为问题数据、罚参数与三元点的普通函数，附带必要展开/计算引理。
- Owner 方向（未冻结）：约束优化/Lagrangian owner，具体路径待 canonical 查重。
- 拆分依据：该函数不应以完整 ADMM 轨道及收敛假设作为构造前提。
- 语义审查重点：ρ 的正值条件与函数定义分开；符号和 residual 约定必须一致。


<a id="unit-admm-orbit"></a>

## ADMM-ORBIT · ADMM 原始变量与乘子更新关系

- 性质：data_and_relation；接口：draft；状态：拟定。
- 预期边界：显式 x1、x2、y、ρ、τ；子问题最小化关系与乘子更新分别给出，参数区间由后续定理要求。
- Owner 方向（未冻结）：ADMM 算法主题 owner，复用约束问题与 Lagrangian。
- 拆分依据：更新格式、子问题求解性质和收敛参数不应强制捆成一个全局 typeclass。
- 语义审查重点：子问题唯一性必须独立核对；不能从旧 uitex 字段名称推断其实际保证。


<a id="unit-admm-subproblem-contract"></a>

## ADMM-SUBPROBLEM-CONTRACT · 子问题唯一性规格的语义审查

- 性质：source_contract_review；接口：draft；状态：拟定。
- 预期边界：审查原 Admm_sub_Isunique 的真实含义与所有调用，再决定其如何进入来源适配与正确的公共唯一性接口。
- Owner 方向（未冻结）：首先是来源合同审查；未解决前不冻结真正唯一性的公共 owner。
- 拆分依据：源定义为 ∃ y, IsMinOn f univ y → x=y，选择 y=x 即可满足，不能按名称当作通常的唯一极小点条件。
- 语义审查重点：禁止无声加强原假设或宣称旧字段已经证明唯一性；如确需修正数学规格，应记录独立问题和新旧陈述关系。


<a id="unit-admm-kkt"></a>

## ADMM-KKT · 显式问题数据上的 KKT 关系

- 性质：shared_predicate；接口：draft；状态：拟定。
- 预期边界：原可行性与两个伴随次梯度条件作为显式 predicate；与迭代过程分离。
- Owner 方向（未冻结）：约束最优性条件 owner，连续线性映射及次梯度表示先统一。
- 拆分依据：KKT 可用于算法以外的数学结果。
- 语义审查重点：现有次梯度 owner 和 adjoint 所需的空间假设独立核查，不能为省桥接直接换成代数对偶。


<a id="unit-bcd-regularity"></a>

## BCD-REGULARITY · 分块目标函数的正则性假设

- 性质：assumption_surface；接口：draft；状态：拟定。
- 预期边界：分别记录 f/g 的下界与半连续性、H 的可微性及梯度 Lipschitz 条件，不强制全部成为轨道构造前提。
- Owner 方向（未冻结）：复用已有半连续、smoothness 和 block-gradient API。
- 拆分依据：原 ProblemData 与 BCD 通过 extends 绑定，数学假设的使用范围应按定理确定。
- 语义审查重点：WithLp 2 乘积表示、不同块梯度以及 proper-space 条件的依赖不可遗漏。


<a id="unit-bcd-orbit"></a>

## BCD-ORBIT · BCD 两块更新与初值

- 性质：data_and_relation；接口：draft；状态：拟定。
- 预期边界：显式 x/y 轨道、c/d 步长、初值及两个 prox 更新；与正则性分开，prox 基础仍是待审查的外部前置项。
- Owner 方向（未冻结）：分块优化算法主题 owner；复用统一 prox 关系，不创造另一套 prox 定义。
- 拆分依据：轨道可以不携带所有正则性，只在证明具体性质时附加需要的条件。
- 语义审查重点：第二块使用 x(k+1) 的顺序不可变；本图尚未纳入完整 prox 依赖，不能据“无单元内前驱”直接开工。


## 原声明到入库单元

<a id="source-optlib-0100"></a>

### OPTLIB-0100 · OptProblem

[原始代码](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Scheme.lean#L19) · 映射状态：proposed

- [ADMM-DATA](#unit-admm-data)：约束优化问题的显式数据（拟定）
- [ADMM-REGULARITY](#unit-admm-regularity)：ADMM 问题假设与解存在条件（拟定）

基于源代码的首轮拆分/复用提案；尚未完成 canonical 审查、完整类型冻结或 Lean 验证。所有相关单元完成后仍须单独恢复此原始声明。

<a id="source-optlib-0101"></a>

### OPTLIB-0101 · Admm_sub_Isunique

[原始代码](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Scheme.lean#L32) · 映射状态：proposed

- [ADMM-SUBPROBLEM-CONTRACT](#unit-admm-subproblem-contract)：子问题唯一性规格的语义审查（拟定）

基于源代码的首轮拆分/复用提案；尚未完成 canonical 审查、完整类型冻结或 Lean 验证。所有相关单元完成后仍须单独恢复此原始声明。

<a id="source-optlib-0102"></a>

### OPTLIB-0102 · Augmented_Lagrangian_Function

[原始代码](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Scheme.lean#L36) · 映射状态：proposed

- [ADMM-DATA](#unit-admm-data)：约束优化问题的显式数据（拟定）
- [ADMM-LAGRANGIAN](#unit-admm-lagrangian)：增广 Lagrangian 的独立函数接口（拟定）

基于源代码的首轮拆分/复用提案；尚未完成 canonical 审查、完整类型冻结或 Lean 验证。所有相关单元完成后仍须单独恢复此原始声明。

<a id="source-optlib-0103"></a>

### OPTLIB-0103 · ADMM

[原始代码](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Scheme.lean#L41) · 映射状态：proposed

- [ADMM-DATA](#unit-admm-data)：约束优化问题的显式数据（拟定）
- [ADMM-REGULARITY](#unit-admm-regularity)：ADMM 问题假设与解存在条件（拟定）
- [ADMM-LAGRANGIAN](#unit-admm-lagrangian)：增广 Lagrangian 的独立函数接口（拟定）
- [ADMM-ORBIT](#unit-admm-orbit)：ADMM 原始变量与乘子更新关系（拟定）
- [ADMM-SUBPROBLEM-CONTRACT](#unit-admm-subproblem-contract)：子问题唯一性规格的语义审查（拟定）

基于源代码的首轮拆分/复用提案；尚未完成 canonical 审查、完整类型冻结或 Lean 验证。所有相关单元完成后仍须单独恢复此原始声明。

<a id="source-optlib-0104"></a>

### OPTLIB-0104 · Convex_KKT

[原始代码](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Scheme.lean#L57) · 映射状态：proposed

- [ADMM-DATA](#unit-admm-data)：约束优化问题的显式数据（拟定）
- [ADMM-KKT](#unit-admm-kkt)：显式问题数据上的 KKT 关系（拟定）

基于源代码的首轮拆分/复用提案；尚未完成 canonical 审查、完整类型冻结或 Lean 验证。所有相关单元完成后仍须单独恢复此原始声明。

<a id="source-optlib-0278"></a>

### OPTLIB-0278 · ProblemData

[原始代码](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/BCD/Scheme.lean#L194) · 映射状态：proposed

- [BCD-REGULARITY](#unit-bcd-regularity)：分块目标函数的正则性假设（拟定）

基于源代码的首轮拆分/复用提案；尚未完成 canonical 审查、完整类型冻结或 Lean 验证。所有相关单元完成后仍须单独恢复此原始声明。

<a id="source-optlib-0279"></a>

### OPTLIB-0279 · BCD

[原始代码](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/BCD/Scheme.lean#L206) · 映射状态：proposed

- [BCD-REGULARITY](#unit-bcd-regularity)：分块目标函数的正则性假设（拟定）
- [BCD-ORBIT](#unit-bcd-orbit)：BCD 两块更新与初值（拟定）

基于源代码的首轮拆分/复用提案；尚未完成 canonical 审查、完整类型冻结或 Lean 验证。所有相关单元完成后仍须单独恢复此原始声明。

<a id="source-optlib-0293"></a>

### OPTLIB-0293 · mono_sum_prop_primal

[原始代码](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/GD/GradientDescent.lean#L32) · 映射状态：proposed

- [SEQ-AVERAGE](#unit-seq-average)：单调实序列的有限平均估计（拟定）

基于源代码的首轮拆分/复用提案；尚未完成 canonical 审查、完整类型冻结或 Lean 验证。所有相关单元完成后仍须单独恢复此原始声明。

<a id="source-optlib-0294"></a>

### OPTLIB-0294 · mono_sum_prop_primal'

[原始代码](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/GD/GradientDescent.lean#L49) · 映射状态：proposed

- [SEQ-AVERAGE](#unit-seq-average)：单调实序列的有限平均估计（拟定）

基于源代码的首轮拆分/复用提案；尚未完成 canonical 审查、完整类型冻结或 Lean 验证。所有相关单元完成后仍须单独恢复此原始声明。

<a id="source-optlib-0295"></a>

### OPTLIB-0295 · mono_sum_prop

[原始代码](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/GD/GradientDescent.lean#L65) · 映射状态：proposed

- [SEQ-AVERAGE](#unit-seq-average)：单调实序列的有限平均估计（拟定）

基于源代码的首轮拆分/复用提案；尚未完成 canonical 审查、完整类型冻结或 Lean 验证。所有相关单元完成后仍须单独恢复此原始声明。

<a id="source-optlib-0296"></a>

### OPTLIB-0296 · GradientDescent

[原始代码](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/GD/GradientDescent.lean#L91) · 映射状态：proposed

- [GD-ORBIT](#unit-gd-orbit)：显式 GD 轨道及更新关系（拟定）
- [GD-REGULARITY](#unit-gd-regularity)：目标函数与梯度的正则性假设（拟定）
- [GD-STEPS](#unit-gd-steps)：步长与光滑常数条件（拟定）
- [GD-SOURCE-ADAPTER](#unit-gd-source-adapter)：旧 GD 数据接口的来源恢复适配（拟定）

基于源代码的首轮拆分/复用提案；尚未完成 canonical 审查、完整类型冻结或 Lean 验证。所有相关单元完成后仍须单独恢复此原始声明。

<a id="source-optlib-0297"></a>

### OPTLIB-0297 · Gradient_Descent_fix_stepsize

[原始代码](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/GD/GradientDescent.lean#L97) · 映射状态：proposed

- [GD-ORBIT](#unit-gd-orbit)：显式 GD 轨道及更新关系（拟定）
- [GD-REGULARITY](#unit-gd-regularity)：目标函数与梯度的正则性假设（拟定）
- [GD-STEPS](#unit-gd-steps)：步长与光滑常数条件（拟定）
- [GD-SOURCE-ADAPTER](#unit-gd-source-adapter)：旧 GD 数据接口的来源恢复适配（拟定）

基于源代码的首轮拆分/复用提案；尚未完成 canonical 审查、完整类型冻结或 Lean 验证。所有相关单元完成后仍须单独恢复此原始声明。

<a id="source-optlib-0298"></a>

### OPTLIB-0298 · 匿名 instance

[原始代码](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/GD/GradientDescent.lean#L103) · 映射状态：proposed

- [GD-ORBIT](#unit-gd-orbit)：显式 GD 轨道及更新关系（拟定）
- [GD-SOURCE-ADAPTER](#unit-gd-source-adapter)：旧 GD 数据接口的来源恢复适配（拟定）

基于源代码的首轮拆分/复用提案；尚未完成 canonical 审查、完整类型冻结或 Lean 验证。所有相关单元完成后仍须单独恢复此原始声明。

<a id="source-optlib-0299"></a>

### OPTLIB-0299 · convex_function

[原始代码](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/GD/GradientDescent.lean#L124) · 映射状态：proposed

- [CONVEX-FIRST-ORDER](#unit-convex-first-order)：凸函数的一阶支撑估计（拟定）

基于源代码的首轮拆分/复用提案；尚未完成 canonical 审查、完整类型冻结或 Lean 验证。所有相关单元完成后仍须单独恢复此原始声明。

<a id="source-optlib-0300"></a>

### OPTLIB-0300 · convex_lipschitz

[原始代码](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/GD/GradientDescent.lean#L133) · 映射状态：proposed

- [GD-REGULARITY](#unit-gd-regularity)：目标函数与梯度的正则性假设（拟定）
- [GD-STEPS](#unit-gd-steps)：步长与光滑常数条件（拟定）
- [SMOOTH-GRAD-UPPER](#unit-smooth-grad-upper)：内积梯度形式的光滑上界桥接（拟定）
- [GD-DESCENT](#unit-gd-descent)：无凸性要求的单步下降估计（拟定）

基于源代码的首轮拆分/复用提案；尚未完成 canonical 审查、完整类型冻结或 Lean 验证。所有相关单元完成后仍须单独恢复此原始声明。

<a id="source-optlib-0301"></a>

### OPTLIB-0301 · point_descent_for_convex

[原始代码](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/GD/GradientDescent.lean#L157) · 映射状态：proposed

- [GD-STEPS](#unit-gd-steps)：步长与光滑常数条件（拟定）
- [GD-SOURCE-ADAPTER](#unit-gd-source-adapter)：旧 GD 数据接口的来源恢复适配（拟定）
- [CONVEX-FIRST-ORDER](#unit-convex-first-order)：凸函数的一阶支撑估计（拟定）
- [GD-POTENTIAL](#unit-gd-potential)：比较点形式的一步势函数不等式（拟定）

基于源代码的首轮拆分/复用提案；尚未完成 canonical 审查、完整类型冻结或 Lean 验证。所有相关单元完成后仍须单独恢复此原始声明。

<a id="source-optlib-0302"></a>

### OPTLIB-0302 · gradient_method

[原始代码](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/GD/GradientDescent.lean#L198) · 映射状态：proposed

- [GD-ORBIT](#unit-gd-orbit)：显式 GD 轨道及更新关系（拟定）
- [GD-REGULARITY](#unit-gd-regularity)：目标函数与梯度的正则性假设（拟定）
- [GD-STEPS](#unit-gd-steps)：步长与光滑常数条件（拟定）
- [GD-SOURCE-ADAPTER](#unit-gd-source-adapter)：旧 GD 数据接口的来源恢复适配（拟定）
- [SEQ-AVERAGE](#unit-seq-average)：单调实序列的有限平均估计（拟定）
- [GD-DESCENT](#unit-gd-descent)：无凸性要求的单步下降估计（拟定）
- [GD-POTENTIAL](#unit-gd-potential)：比较点形式的一步势函数不等式（拟定）
- [SEQ-TELESCOPE](#unit-seq-telescope)：势差控制的有限累积估计（拟定）
- [GD-RATE](#unit-gd-rate)：由统一接口导出固定步长 O(1/k)（拟定）

基于源代码的首轮拆分/复用提案；尚未完成 canonical 审查、完整类型冻结或 Lean 验证。所有相关单元完成后仍须单独恢复此原始声明。

<a id="source-optlib-0695"></a>

### OPTLIB-0695 · lipschitz_continuous_upper_bound

[原始代码](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/Lsmooth.lean#L49) · 映射状态：proposed

- [SMOOTH-DERIV-UPPER](#unit-smooth-deriv-upper)：Fréchet 导数形式的光滑二次上界（拟定）

基于源代码的首轮拆分/复用提案；尚未完成 canonical 审查、完整类型冻结或 Lean 验证。所有相关单元完成后仍须单独恢复此原始声明。

<a id="source-optlib-0697"></a>

### OPTLIB-0697 · lipschitz_continuos_upper_bound'

[原始代码](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/Lsmooth.lean#L146) · 映射状态：proposed

- [SMOOTH-DERIV-UPPER](#unit-smooth-deriv-upper)：Fréchet 导数形式的光滑二次上界（拟定）
- [SMOOTH-GRAD-UPPER](#unit-smooth-grad-upper)：内积梯度形式的光滑上界桥接（拟定）

基于源代码的首轮拆分/复用提案；尚未完成 canonical 审查、完整类型冻结或 Lean 验证。所有相关单元完成后仍须单独恢复此原始声明。
