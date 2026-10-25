# 次梯度范数界与Lipschitz三来源验收

实现提交 `fd7f1048346a4befe710b84d7d73cf56e10b6842`；仅本地optlib-merge，无push。

新增1一般实赋范空间的有界连续支撑→Lipschitz接口；只需各点存在支撑，无Complete/inner/FiniteDim。反向复用既有closure norm界，源0337允许G=0且不加凸性/Complete。0336/38的原Complete/hf/hc及全部Riesz运输完整保留；iff映射双owner，三来源两目标属于多对多，不以机械压缩冒充归并。

累计273/815来源验收；237原theorem/lemma→150主接口（104新、44既有定理、2既有定义），另9公开helper；新增公共定理总113。数据定义、class和instance由来源账本另列。

多对一57组，其中定理组55、定义复用2；进入定理的重复入口减少80。一对一85、一对多0、多对多4，拆分与helper成本明确，不用单一压缩率代替数学价值。

验证：320 core/root记录（318精确owner哈希复用、2本轮编译），273来源恢复、250使用例、671不同声明完整类型/公理审计、69数据打印体、5Books及旧证书体。无sorry/admit/新axiom，串行固定版本Lean，未运行lake build。全Books/剩余Optlib不在本批验证范围。

[原合同](subgradientmethod-source-4.13-contracts.json), [冻结计划](sgm-lipschitz-plan.json), [验证](sgm-lipschitz-validation.json), [独立审查](sgm-lipschitz-independent-contract-review.json)。

下一：SubgradientMethod九字段来源类、无class的一步与累计potential以及三种有限步率
