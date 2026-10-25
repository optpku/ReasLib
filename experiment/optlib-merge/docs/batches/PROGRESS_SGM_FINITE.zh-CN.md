# 次梯度三有限步率及九字段来源类验收

实现提交 `b235fbac55e7d27f92cc980eac2b75207f507f7d`；仅本地optlib-merge，无push。

三原有限步率共用1个有限前缀累计potential，另1公开一步helper；保留实际范数误差与负终点势函数，允许零步长、n=0及任意比较点。源9字段class完整留在来源层，无公共算法class负担；0340无Complete、0341/342原Complete保留。固定距离先用a‖g‖=s替换误差，再乘G≥0缩放权重，不除G或强化G>0。

累计277/815来源验收；240原theorem/lemma→151主接口（105新、44既有定理、2既有定义），另10公开helper；新增公共定理总115。数据定义、class和instance由来源账本另列。

多对一58组，其中定理组56、定义复用2；进入定理的重复入口减少82。一对一85、一对多0、多对多4，拆分与helper成本明确，不用单一压缩率代替数学价值。

验证：321 core/root记录（319精确owner哈希复用、2本轮编译），277来源恢复、256使用例、687不同声明完整类型/公理审计、70数据打印体、5Books及旧证书体。无sorry/admit/新axiom，串行固定版本Lean，未运行lake build。全Books/剩余Optlib不在本批验证范围。

[原合同](subgradientmethod-source-4.13-contracts.json), [冻结计划](sgm-finite-plan.json), [验证](sgm-finite-validation.json), [独立审查](sgm-finite-independent-contract-review.json)。

下一：SubgradientMethod最后递减步长best-value收敛：复用mathlib小量求和，保留无Complete及不要求平方可和
