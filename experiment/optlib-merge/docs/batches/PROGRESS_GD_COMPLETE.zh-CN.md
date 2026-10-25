# GD 合并验收

本地实现提交 `3bddc34a1ccb3725de7ffa19beb6375e71acb53e`；只操作 optlib-merge，无 push。

本批10个来源：7条lemma、2个class、1个匿名instance，全部五gate与11个设计单元验收。

三个新公共结果位于 ReasLib/Analysis/Optimization/GradientDescent.lean：

- 单步光滑上界：任意实步长，无凸性，允许L=0；原a/2下降系数由更精确系数特化。
- 距离势差：任意比较点，允许零步长，用乘积条件L*a≤1避免多余正常数。
- 显式轨道固定步长O(1/k)：只传轨道更新、函数正则性与必要步长条件，不要求比较点最优或空间有限维。

三个序列辅助分别恢复n+1/n+2边界，共用 mathlib Finset.card_nsmul_le_sum，不新增包装。
旧convex_function复用已入库点级Fréchet一阶支撑。旧两个九字段class通过完整Equiv运输到显式canonical数据；匿名instance按原4.13实际名字识别并验证所有字段。适配层仅在测试中，不进入公共core，不新增全局parallel instance。

7条原结论对应5个主接口：3条本批新定理、1条前批公共定理和1条mathlib既有定理。两class与instance另计，不冒充theorem数量。来源helper的证明依赖与主效果分别记录；每个原ID只记一次主效果。

累计141/815项验收：135条theorem/lemma、3实例、1定义、2class。
135条原结论对应87个主接口：71新增、16既有；30组多对一涉及74项，减少44个重复入口；53组一对一、2组多对多，无新增公开helper。不计算误导性全库压缩率。

验证：293个core/root记录，其中291按精确源码哈希复用、2模块本轮编译；141项原恢复与数据等价；56使用例；239个完整类型/公理审计；5个教材消费者及旧裸@轨道证书体通过。原GradientMethod.lean与旧证书文件逐字保持；任务副本只将总import Mathlib移除，全部陈述和证明保持。Books最小导入闭包按声明源根串行编译并记录哈希。未运行lake build，无sorry/admit/新axiom，仅允许标准三公理。

[技术验证](gd-validation.json)、[原合同](gd-source-4.13-contracts.json)、[独立合同复核](gd-independent-contract-review.json)、[接口与DAG](gd-plan.json)。

下一前沿StronglyConvex：定义构造/消去与唯一性优先canonical复用，中心二次扰动、强单调性iff、点级强一阶下界进入统一接口。m除唯一性外保持任意实数，导数层无需完备性；之后推进强凸GD。
