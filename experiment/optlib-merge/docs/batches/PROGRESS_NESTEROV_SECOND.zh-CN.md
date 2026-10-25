# NesterovAccelerationSecond完整5来源验收

实现提交 `b907665e4d87f205104a028f6e4031e40c5004d8`；仅本地optlib-merge，无push。

原20/18字段及6数据通过两组Equiv和fixedToVariable完整保留，原instance略写的z已在原4.13以六rfl证明确认p.z。源gamma0half/gamma1one、all-n参数界和initial反向保留；公共轨道只用正索引。两原率共享一个变步长混合梯度/辅助近端公共率，另新增一步精确theta²残差helper；两个复合加速算法实际复用既有代数序加权累积owner，不重复计新增。公共点允许a0、要求theta正；公共率允许L0，原k0系数完整恢复。

累计242/815来源验收；213原theorem/lemma→134主接口（102新、30既有定理、2既有定义），另9公开helper；新增公共定理总111。数据定义、class和instance由来源账本另列。

多对一51组，其中定理组49、定义复用2；进入定理的重复入口减少74。一对一77、一对多1、多对多2，拆分与helper成本明确，不用单一压缩率代替数学价值。

验证：317 core/root记录（315精确owner哈希复用、2本轮编译），242来源恢复、191使用例、543不同声明完整类型/公理审计、47数据打印体、5Books及旧证书体。无sorry/admit/新axiom，串行固定版本Lean，未运行lake build。全Books/剩余Optlib不在本批验证范围。

[原合同](nesterovaccelerationsecond-source-4.13-contracts.json), [冻结计划](nas-plan.json), [验证](nas-validation.json), [独立审查](nas-independent-contract-review.json)。

下一：ADMM Inv_bounded八引理canonical复用，优先消除多余满射与常数乘积证明链
