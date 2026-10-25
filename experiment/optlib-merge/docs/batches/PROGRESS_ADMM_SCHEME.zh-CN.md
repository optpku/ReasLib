# ADMM Scheme完整5数据来源验收

实现提交 `6179def1eab7118864d81deebc95aa289c2ed9e9`；仅本地optlib-merge，无push。

5个原class/def完整恢复，本批新增1公共定义、0公共定理。一般增广Lagrangian使用任意原类型X、残差和连续对偶乘子，codomain仅seminormed/realnormed；允许负罚系数。原OptProblem强存在性保留为可行集与全域极小点集交非空；名为唯一性的谓词原体恒真，仅在OrbitData擦除对应两proof字段，两个Equiv/10数据投影及原顺序更新完整恢复。KKT三条件经负伴随到continuousdual复合桥恢复，不新增公共问题/算法/KKT class。两处语义边界有已编译反例，详ADMM_SEMANTICS.zh-CN.md。原3FiniteDim/无Complete参数完整保留。

累计255/815来源验收；221原theorem/lemma→140主接口（102新、36既有定理、2既有定义），另9公开helper；新增公共定理总111。数据定义、class和instance由来源账本另列。

多对一53组，其中定理组51、定义复用2；进入定理的重复入口减少76。一对一81、一对多1、多对多2，拆分与helper成本明确，不用单一压缩率代替数学价值。

验证：318 core/root记录（316精确owner哈希复用、2本轮编译），255来源恢复、215使用例、611不同声明完整类型/公理审计、59数据打印体、5Books及旧证书体。无sorry/admit/新axiom，串行固定版本Lean，未运行lake build。全Books/剩余Optlib不在本批验证范围。

[原合同](scheme-source-4.13-contracts.json), [冻结计划](scheme-plan.json), [验证](scheme-validation.json), [独立审查](scheme-independent-contract-review.json)。

下一：LASSO矩阵/坐标prox canonical复用、通用CLM平方范数梯度及17字段到PG15字段传输
