# 算法终端结论

本页区分算法定义、收敛率、目标值极限、驻定性与整条轨道收敛。表中假设均是相应定理的显式条件；不能只凭算法名或更新式声称收敛。

## GD与凸PG的定量保证

设 `z` 为极小点，`R₀ = ‖x₀-z‖`。GD使用实际递推 `xₖ₊₁ = xₖ-a∇f(xₖ)`；凸PG使用 `xₖ₊₁ ∈ prox[a h] (xₖ-a∇f(xₖ))`。对凸、L光滑的 `f`，PG另外要求凸实值 `h`，固定步长满足 `a>0`、`La≤1` 时，每个整数 `k≥1` 都有

\[
0\le f(x_k)-f(z)\le\frac{R_0^2}{2ak}\quad\text{（GD）},\qquad
0\le (f+h)(x_k)-(f+h)(z)\le\frac{R_0^2}{2ak}\quad\text{（凸PG）}.
\]

当 `L>0`、`a=1/L` 时，右侧就是 `L R₀²/(2k)`。要把目标值误差降到 `ε>0`，取整数 `k≥1` 且 `k≥R₀²/(2aε)` 即可；标准步长下为 `k≥L R₀²/(2ε)`。这是最后迭代点的目标值界，不能据此宣称一般凸情形的迭代点距离也有 `O(1/k)` 率。

- GD：`gradient_method_rate`、`gradient_method_inverse_smoothness_rate`、`gradient_method_gap_le_of_iteration_budget`；直接用于 `gradient_method`，不要求用户另证递推等式。
- 凸PG：`proximal_gradient_gap_bounds`、`proximal_gradient_inverse_smoothness_gap_bounds`、`proximal_gradient_gap_le_of_iteration_budget`；输入为近端更新式和数学假设，输出为误差界。
- 原通用轨道版本 `gradient_descent_rate`、`proximal_gradient_rate` 完整保留，允许任意比较点；它们与PG的新接口适用于完备实内积空间。实际 `gradient_method` 定义及上述直接GD接口沿用其有限维条件。

对于 `m>0` 的强凸GD，`L>0` 且 `0<a≤2/(m+L)` 时，`strongConvex_gradient_descent_rates` 和实际递推版本 `strongConvex_gradient_method_rates` 证明

\[
q=1-\frac{2amL}{m+L}\in[0,1),\qquad
\|x_k-z\|^2\le q^kR_0^2,\qquad
0\le f(x_k)-f(z)\le\frac L2q^kR_0^2.
\]

取 `a=2/(m+L)`，则 `q=((L-m)/(L+m))²`。这里梯度为零由极小点推出，几何因子的范围及两个率界均在Lean中证明。

[定量调用示例](../test/GradientRates.lean)包括GD与PG的精度预算、标准步长常数、强凸的平衡步长因子，以及 `L=a=1`、`R₀²≤1` 时500次更新保证误差不超过 `1/1000` 的核验。所有接口都从更新式和数学条件推出率界，无需先验收敛或先验率假设。

| 算法 | 已证明的终端结论 | 主要假设与边界 |
| --- | --- | --- |
| GD | `O(1/k)`目标值界及目标值趋于最小值；有限维时整轨收敛到某个极小点 | 凸、L光滑、极小点存在、固定正步长且`La ≤ 1`；实际`gradient_method`递推也已接入，无需预先给定极限 |
| 强凸GD | 几何平方距离界、目标值几何界及范数收敛；实际递推收敛到给定极小点 | 强凸常数`m>0`、`L>0`、`0<a≤2/(m+L)`；由极小点推出梯度为零，不额外假定迭代点收敛 |
| 凸PG | `O(1/k)`目标值界及目标值收敛；有限维实值复合目标的整轨收敛 | 凸、L光滑部分、极小点存在、`0<a`且`La≤1`；无需KL、先验轨道有界或先验步长消失 |
| Nesterov光滑加速 | 标准权重`2/(k+2)`下的显式`O(1/k²)`界及目标值收敛 | 凸、`L>0`、极小点存在及实际仿射/梯度更新；权重递推与趋零已证明。此结论不宣称迭代点收敛 |
| 加速PG、平均型加速PG | 标准权重下的显式`O(1/k²)`界及目标值收敛 | 凸复合目标、固定`a>0`且`La≤1`、极小点存在及实际近端/仿射更新；不宣称一般加速轨道整点收敛 |
| 非凸EReal PG | 平方可和、聚点临界；KL下有限长度、整轨同点临界收敛及相应平方根KL率 | 正步长有界、严格下降范围、有限初值、目标有下界、紧轨道、聚点处LSC及KL等条件分别见定理 |
| 次梯度法 | 渐消且总和发散步长下，历史最佳目标值趋于最优值 | 所选次梯度有界、支持与实际更新成立、存在比较极小值；不冒称最后迭代点收敛 |
| Mirror-C镜像下降 | 有限值复合情形的Bregman势函数界及历史最佳目标值收敛；已有平方根预定义步长已直接接入 | Lipschitz实值`f`、凸实值`g`、强凸可微实值镜像势；允许目标非光滑。不等于任意EReal约束型Mirror-C或最后迭代点收敛 |
| 非欧梯度法 | 实际递推的下降、导数范数平方可和、导数趋零，所有范数聚点驻定 | L光滑、`L>0`、目标有下界，所选方向必须属于真正的`normingDirections`；任意target成员资格不足以保证下降 |
| 凸ADMM | 可行性残差、第二块像增量平方可和；有限维时收敛到一个KKT三元组 | 凸目标、KKT点存在、正罚参数及允许松弛区间；整轨三元组结论另外要求两个块算子单射 |
| 非凸BCD | 平方可和、聚点临界；KL下有限长度、整轨临界点收敛及局部几何尾部率 | 光滑耦合项、适当正块步长界、目标有下界、紧轨道、聚点LSC及KL等条件分别见定理 |
| 贪心投影 | 实际递推的势函数下降、增量平方可和，并收敛到共同可行点 | 非空闭凸集合族、交集非空、最远集合选择规则；整轨结论使用proper Hilbert空间，有限维自动满足 |
| 正确欧氏贪心线性可行性 | 自动构造最远约束选择器，实际递推收敛到非负线性等式解 | 使用`EuclideanSpace`几何，问题可行；允许零行和冗余行。非零行投影的分母已证明为欧氏范数平方 |

## 入口与使用

`import ReasLib`或`import ReasLib.Optimization`均包含这些接口。较小的直接入口：

- [GD收敛](../ReasLib/Optimization/Algorithms/GradientDescent/Convergence.lean)
- [凸PG收敛](../ReasLib/Optimization/Algorithms/ProximalGradient/ConvexConvergence.lean)
- [加速PG](../ReasLib/Optimization/Algorithms/ProximalGradient/Accelerated.lean)与[平均型加速PG](../ReasLib/Optimization/Algorithms/ProximalGradient/AveragedAccelerated.lean)
- [Nesterov光滑加速梯度](../ReasLib/Optimization/Algorithms/AcceleratedGradient/Nesterov.lean)
- [镜像下降收敛](../ReasLib/Optimization/Algorithms/MirrorDescent/Convergence.lean)
- [非欧梯度驻定性](../ReasLib/Optimization/Algorithms/NonEuclideanGradient/Convergence.lean)
- [贪心投影收敛](../ReasLib/Optimization/Algorithms/Feasibility/GreedyProjectionConvergence.lean)
- [欧氏线性可行性实现](../ReasLib/Optimization/Algorithms/Feasibility/EuclideanGreedyLinearFeasibility.lean)
- [Lean调用示例](../test/AlgorithmConvergence.lean)

优化模块统一位于 `ReasLib/Optimization/`，分为 `Problems`、`Constraints`、`Optimality`、`Duality`、`Proximal`、`Algorithms` 和 `Applications`。`ReasLib.Optimization` 汇总公共数学接口；内部证明由使用它们的算法模块引入，不在总入口单独列出。原 `ReasLib.Analysis.Optimization.*` 路径已移除，库内教材与恢复文件的导入已相应更新。

通用分析内容继续放在 `Analysis`：强制性见 `Analysis.Normed.Coercive`，函数对称性见 `Analysis.FunctionSymmetry`，Huber 函数见 `Analysis.SpecialFunctions.Huber`，通用递推估计见 `Analysis.SpecificLimits.QuadraticRecurrence` 与 `Analysis.SpecificLimits.DiminishingRecurrence`。

标量近端公式分别在 `Proximal.Scalar.Linear`、`AbsoluteValue`、`Cubic`、`LogBarrier` 中实现，区间指示函数的近端公式在 `Proximal.Indicator`。这里 `Scalar` 表示变量属于 `ℝ`；`Proximal.RealValued` 表示一般空间上实值目标函数的近端结果。目录迁移保留原公共声明名称、数学陈述、证明、署名和来源记录，文件对应关系见[迁移记录](integration/optimization-layout.json)。

优化目录内部按数学职责组织，完整导入仍使用 `ReasLib.Optimization`。重命名后的旧路径不提供转发模块；声明名称、数学陈述和证明保留，模块拆分与声明归属见[内部组织记录](integration/optimization-internal-layout.json)。

| 内容 | 直接模块（相对于 `ReasLib.Optimization`） |
| --- | --- |
| 近端定义、基本变换、存在唯一性、最优性、非扩张性 | `Proximal.Defs`、`Basic`、`Existence`、`Optimality`、`Nonexpansive` |
| 梯度法的递推、下降、率、强凸结果、极限 | `Algorithms.GradientDescent.Iteration`、`Descent`、`Rate`、`StrongConvex`、`Convergence` |
| 次梯度法的单步估计、有限步界与历史最佳值收敛 | `Algorithms.Subgradient.Bounds`、`Convergence`；`Bounds` 不定义递推序列 |
| 凸PG的下降、率、极限 | `Algorithms.ProximalGradient.Descent`、`ConvexRate`、`ConvexConvergence` |
| 非凸PG的下降、值极限、驻定性、KL收敛 | `Algorithms.ProximalGradient.NonconvexDescent`、`NonconvexConvergence`、`Stationarity`、`KLConvergence` |
| 光滑加速梯度法 | `Algorithms.AcceleratedGradient.Nesterov`；公共加速权重在 `Algorithms.Acceleration` |
| 镜像下降与非欧梯度法 | 分别位于 `Algorithms.MirrorDescent` 和 `Algorithms.NonEuclideanGradient` |
| 分块坐标下降 | `Algorithms.BlockCoordinateDescent.Scheme`、`Convergence` |
| 凸ADMM的实际轨道下降与收敛 | `Algorithms.ADMM.ConvexDescent`、`ConvexConvergence`；原私有证明按阶段保存在 `Algorithms.ADMM.Internal` |

ADMM的通用势函数估计与能量判据分别在 `Algorithms.ADMM.PotentialDescent`、`EnergyConvergence`。交替最小化的问题模型位于 `Problems.AlternatingMinimization`；对偶分块近端梯度的问题模型位于 `Problems.DualBlockProximalGradient`，二者不充当算法收敛结论。

## 指示函数近端映射的公共接口

导入 `ReasLib.Optimization.Proximal.Indicator` 后，新代码使用
`prox_extendedIndicator_eq_projection_mapping C hC x`，结论为
`prox[extendedIndicator C] x = P[C] x`，其中 `hC : C.Nonempty`。

| 声明 | 用途 |
| --- | --- |
| `prox_extendedIndicator_eq_projection_mapping` | 推荐的公共数学接口；库内近端与PG结果使用这个名称 |
| `source0_prox_extendedIndicator_eq_projection_mapping` | 来源保留声明，具有相同结论，保留其独立原证明及来源对应关系 |

两份声明和各自原证明均保留。来源保留声明不作为新代码的推荐名称，也不改成转发别名；本次调整不增删数学声明。

## 已核验的原公式问题

原`GreedyLinearFeasibility.iterate`把普通函数空间的sup范数平方用作行修正分母。对可行等式`x₁+x₂=1`，从`(0,0)`出发会依次得到`(1,1)`、`(0,0)`，形成二周期；唯一行选择器仍满足其原有admissibility条件。[Lean反例](../test/GreedyLinearFeasibilityCounterexample.lean)证明了该轨道不收敛。

该来源公式及原有声明完整保留，未给它添加错误的收敛断言。应使用`EuclideanGreedyLinearFeasibility.iterate`；它的选择器、几何行公式和可行点收敛均已证明。两个定义的数据含义不同，不能用一个兼容别名冒称等价。

## 尚未覆盖的范围

`NonnegativeAffineFeasibility`及`DualProjectedSubgradientLP`仍有递推定义与基础性质，其专属终端收敛链尚未提升到ReasLib。`PartialAveraging`当前是消费给定率界的转换引理，不独立证明某个算法的率。任意EReal约束型Mirror-C也不能由本轮有限值定理自动推出收敛。

这些范围仍须独立推进。原Optlib的815项来源覆盖及695条原结论恢复，不应被解释为库内每种教材算法都已有完整的通用收敛理论。
