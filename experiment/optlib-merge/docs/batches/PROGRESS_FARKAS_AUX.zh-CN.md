# Farkas前十一来源canonical及私有辅助验收

实现提交 `fc6e4f391259b553555694cae75e50e9f211f7fe`；仅本地optlib-merge，无push。

11来源共用既有系数表示、序极限、正负部分、有限和重索引、max/membership及不交集接口；其中10个原private仅留完整来源恢复，未提升公共core。两个数值符号方向与三种Nat平移不交集分别canonical规范化，不把移除旧编码称为新优化数学。无新增公共定理或helper。324core/root与旧消费者、5Books和legacy仅严格source/log SHA复用，275旧日志通过既有relocation解析；本批没有重编旧Books。新增Recovery/混合root-Smoke/audit三项实际串行编译，独立核验通过。

累计301/815来源验收；259原theorem/lemma→163主接口（108新、53既有定理、2既有定义），另10公开helper；新增公共定理总118。数据定义、class和instance由来源账本另列。

多对一63组，其中定理组61、定义复用2；进入定理的重复入口减少89。一对一92、一对多0、多对多4，拆分与helper成本明确，不用单一压缩率代替数学价值。

验证：324 core/root记录（324精确owner哈希复用、0本轮编译），301来源恢复、268使用例、734不同声明完整类型/公理审计、75数据打印体、5Books及旧证书体。无sorry/admit/新axiom，串行固定版本Lean，未运行lake build。全Books/剩余Optlib不在本批验证范围。

[原合同](farkas-source-4.13-contracts.json), [冻结计划](farkas-aux-plan.json), [验证](farkas-aux-validation.json), [独立审查](farkas-aux-independent-contract-review.json)。

下一：Farkas0392–0395混合有限生成表示/闭性：FG.restrictScalars与finite-generating-family，真恢复Nat生成族并复用Closed
