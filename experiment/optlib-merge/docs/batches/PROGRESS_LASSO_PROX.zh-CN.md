# LASSO坐标软阈值近端来源验收

实现提交 `5cd152f7d52fe942bd279c24b79d0dd919fbd96d`；仅本地optlib-merge，无push。

原完整norm_one_proximal通过已有坐标可分离近端与标量absolute-value soft threshold恢复，0新增公共数学。保留原t>0、μ>0、h形状、x/xm、PNat Euclidean L2与逐坐标Real.sign/max。私有表示桥统一sign/posPart并经实值到EReal有限和运输。七例含实际LASSO更新、阈值0与±边界、零输入、空坐标及负阈值反例。

累计267/815来源验收；233原theorem/lemma→148主接口（103新、43既有定理、2既有定义），另9公开helper；新增公共定理总112。数据定义、class和instance由来源账本另列。

多对一56组，其中定理组54、定义复用2；进入定理的重复入口减少79。一对一86、一对多0、多对多3，拆分与helper成本明确，不用单一压缩率代替数学价值。

验证：319 core/root记录（318精确owner哈希复用、1本轮编译），267来源恢复、240使用例、634不同声明完整类型/公理审计、59数据打印体、5Books及旧证书体。无sorry/admit/新axiom，串行固定版本Lean，未运行lake build。全Books/剩余Optlib不在本批验证范围。

[原合同](lasso-source-4.13-contracts.json), [冻结计划](lasso-prox-plan.json), [验证](lasso-prox-validation.json), [独立审查](lasso-prox-independent-contract-review.json)。

下一：LASSO原17字段结构到精简数据的Equiv、向PG15字段显式传输与最终收敛率
