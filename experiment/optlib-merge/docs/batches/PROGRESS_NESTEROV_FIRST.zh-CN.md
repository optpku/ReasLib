# NesterovAccelerationFirst完整5来源验收

实现提交 `4ea21c7d21c85debd274f74a59840f6c6e9bf925`；仅本地optlib-merge，无push。

原general18/fixed16字段分别双向对应，保留l/x/y/t/γ五数据及函数；原固定到可变实例只作单向转换，5数据投影rfl。两原收敛率共享一个变步长显式轨道公共接口，固定率为其参数特化，含k0。新增近端加速精确残差一步估计及有序环通用加权累积两个helper，成本公开：本批1主+2helper=3新公共定理。通用累积不依赖优化、除法、乘法交换律或权重正性；公共点估计允许a/theta零，公共率允许L0。来源positiveL、正步长/权重、原动量与初值均完整保留，无h连续/Proper新增假设。

累计237/815来源验收；211原theorem/lemma→133主接口（101新、30既有定理、2既有定义），另8公开helper；新增公共定理总109。数据定义、class和instance由来源账本另列。

多对一50组，其中定理组48、定义复用2；进入定理的重复入口减少73。一对一77、一对多1、多对多2，拆分与helper成本明确，不用单一压缩率代替数学价值。

验证：316 core/root记录（313精确owner哈希复用、3本轮编译），237来源恢复、175使用例、485不同声明完整类型/公理审计、39数据打印体、5Books及旧证书体。无sorry/admit/新axiom，串行固定版本Lean，未运行lake build。全Books/剩余Optlib不在本批验证范围。

[原合同](nesterovaccelerationfirst-source-4.13-contracts.json), [冻结计划](naf-plan.json), [验证](naf-validation.json), [独立审查](naf-independent-contract-review.json)。

下一：NesterovAccelerationSecond混合点梯度与辅助近端一步估计，复用既有加权scalar累积及五来源数据恢复
