# 近端关系与变换canonical复用验收

实现提交 `44760dbb4d2a68520163092eb2fc5dde081bbc51`；仅本地optlib-merge，无push。

9来源全部验收：0710/711两定义直接复用既有EReal prox；唯一新增mem_prox_toEReal_iff计公共运输helper。七性质对应6既有主目标，其中720显式拆为distance凸性与pow闭包，smul为证明依赖；722/723共享缩放平移，724/725共享二次扰动，725常数消去依赖prox_add_const。719复用此前0488相同的严格凸唯一性，721复用0499/501相同univ桥。无平行prox定义或变换包装，无Complete/Proper假设。新增10使用例覆盖负缩放、无Complete唯一性、纯Normed数据和全部变换。

累计213/815来源验收；196原theorem/lemma→123主接口（93新、28既有定理、2既有定义），另5公开helper；新增公共定理总98。数据定义、class和instance由来源账本另列。

多对一45组，其中定理组43、定义复用2；进入定理的重复入口减少68。一对一72、一对多1、多对多2，拆分与helper成本明确，不用单一压缩率代替数学价值。

验证：309 core/root记录（307精确owner哈希复用、2本轮编译），213来源恢复、120使用例、366不同声明完整类型/公理审计、20数据打印体、5Books及旧证书体。无sorry/admit/新axiom，串行固定版本Lean，未运行lake build。全Books/剩余Optlib不在本批验证范围。

[原合同](proximal-source-4.13-contracts.json), [冻结计划](prox-views-plan.json), [验证](prox-views-validation.json), [独立审查](prox-views-independent-contract-review.json)。

下一：Proximal其余11项：存在紧性、三choice数据适配及KKT
