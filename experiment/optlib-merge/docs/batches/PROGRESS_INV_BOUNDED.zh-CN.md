# ADMM Inv_bounded完整8来源canonical验收

实现提交 `9f0618e079c2a8999034d25a7719be52020201ba`；仅本地optlib-merge，无push。

8原引理复用6个既有公共接口，零新增公共定理/helper。核与伴随复合单射统一；A†A与A的范数下界复用同一finite-domain反Lipschitz接口，去除原满射/开映射/两常数相乘证明链。严格C>0及实际零Hilbert子空间验证通过；较弱normed陪域无需Inner/Complete，原0002..8的双Complete及0008旧证明才需实例仍完整保留。两个ADMM误差序列normbound形状已检查，全ADMM收敛尚未编译。

累计250/815来源验收；221原theorem/lemma→140主接口（102新、36既有定理、2既有定义），另9公开helper；新增公共定理总111。数据定义、class和instance由来源账本另列。

多对一53组，其中定理组51、定义复用2；进入定理的重复入口减少76。一对一81、一对多1、多对多2，拆分与helper成本明确，不用单一压缩率代替数学价值。

验证：317 core/root记录（316精确owner哈希复用、1本轮编译），250来源恢复、199使用例、557不同声明完整类型/公理审计、47数据打印体、5Books及旧证书体。无sorry/admit/新axiom，串行固定版本Lean，未运行lake build。全Books/剩余Optlib不在本批验证范围。

[原合同](inv_bounded-source-4.13-contracts.json), [冻结计划](inv-plan.json), [验证](inv-validation.json), [独立审查](inv-independent-contract-review.json)。

下一：ADMM Scheme强存在性、恒真唯一性来源适配、一般连续对偶增广Lagrangian与KKT表示桥
