# NesterovSmooth完整3来源验收

实现提交 `7a5b6938ceaeaf7e0c4cec08e07eee1a081d204d`；仅本地optlib-merge，无push。

原十二字段class（4数据8证明）与显式数据双向对应，x/yPNat/v/l投影rfl，保留原1/γ更新，不无条件改写零权重数据。两个原结论以GD potential和凸组合统一为一般权重一步估计及累计率；一步含θ=0和1，累计率只约束正索引权重并保留最优点/递推，不添加x0初值。原PNat/Nat饱和前驱和首步完整恢复。两个新主定理，无新增helper，不宣称名称压缩。Lean4.30结构打印强制proofs=false导致的PNat证明实例省略，由proofs.threshold设置解决，最终完整合同无省略。

累计232/815来源验收；209原theorem/lemma→132主接口（100新、30既有定理、2既有定义），另6公开helper；新增公共定理总106。数据定义、class和instance由来源账本另列。

多对一49组，其中定理组47、定义复用2；进入定理的重复入口减少72。一对一77、一对多1、多对多2，拆分与helper成本明确，不用单一压缩率代替数学价值。

验证：314 core/root记录（312精确owner哈希复用、2本轮编译），232来源恢复、159使用例、433不同声明完整类型/公理审计、31数据打印体、5Books及旧证书体。无sorry/admit/新axiom，串行固定版本Lean，未运行lake build。全Books/剩余Optlib不在本批验证范围。

[原合同](nesterovsmooth-source-4.13-contracts.json), [冻结计划](ns-plan.json), [验证](ns-validation.json), [独立审查](ns-independent-contract-review.json)。

下一：NesterovAccelerationFirst可变步长与固定步长两率归并、数据保真及共享加权potential累积
