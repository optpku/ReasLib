# LSmooth 合并验收

本地实现提交 `af6c74afa5527858e5b71040aa244d774699b498`；唯一分支optlib-merge，无push。

全部10个原theorem已完成来源五gate与5个数学单元验收，成为6条新增公共接口。
其中0695/0697二合一；最后五个方向/iff通过两个公共等价关系恢复，0703实际组合两目标，按5→2多对多记录，不制造压缩率。

## 实质抽象

- 统一沿用既有is_l_smooth_on，二次上界用canonical fderiv且允许零常数和局部凸域；不要求目标函数凸。
- 一般映射的余强制性→Lipschitz不要求梯度、凸域或完备性。
- 全局quadratic upper-model+min→norm/value gap不要求可微或凸，也不要求向量场是真梯度。0698与余强制性的Bregman证明共用该结果，删除原两遍梯度步代数。
- 二次偏移凸性↔upper-model允许任意实L且无需完备性。
- 最后两个余强制性等价保持全空间与严格正常数。canonical gradient的默认零行为通过明确Differentiable conjunction排除。

独立合同审核确认10项。0698的xm/l及0699的s/l独立隐参打印顺序交换，使用具名参数运输；不宣称裸多态binder顺序完全相同。

累计131个原项验收：128条theorem/lemma、2实例、1定义。128条原结论对应83个公共主接口（68新、15既有），29组多对一涉及70条来源、减少41入口；50组一对一、2组多对多，无新增公开helper。

验证：292个core/root记录，131项恢复及定义体证据，50使用例，217不同声明完整类型/公理审计，3教材消费者通过。6个新使用例含零光滑常数、负model常数、不完备空间、任意模型场在min处消失，以及后续GD可复用的梯度步非扩张性。仅允许propext/Classical.choice/Quot.sound，未运行lake build。

[技术记录](lsmooth-validation.json)、[独立审查](lsmooth-independent-contract-review.json)、[冻结方案与真实DAG](lsmooth-plan.json)、[原完整类型](lsmooth-source-4.13-contracts.json)。既有LSmooth定义文件及构建版本保持原字节。

下一GD批按显式轨道/更新、函数正则性与步长条件拆开，先canonical序列求和，再单步下降、势差及固定步长率；不把比较点偷偷加强为最优解。
