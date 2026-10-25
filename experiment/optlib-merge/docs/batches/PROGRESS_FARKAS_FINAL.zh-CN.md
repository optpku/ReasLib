# Farkas全十六来源与连续对偶主接口验收

实现提交 `eecb26bdc4d9ce7dd15b280679d4a5956baa028d`；仅本地optlib-merge，无push。

新增一个任意有限索引族、Hausdorff局部凸实TVS上的连续对偶Farkas等价；自由λ、弱非负μ及严格负证书保留，无Complete/Inner/环境FiniteDim假设。原Euclidean向量证书仅在来源层通过Riesz双向恢复。既有矩阵Farkas模块与基线字节相同，未引入平行定义/helper。新增模块/root及25旧root消费者、来源恢复、4边界/实际优化消费者、完整type/axiom、5Books+legacy实际串行重验；另两旧矩阵Books消费者及5项补依赖编译通过，缺缓存初次失败和解决证据保留。其余323core精确哈希复用，不声称全部core/Books重编。至此Farkas原16项全部gate验收。

累计306/815来源验收；264原theorem/lemma→165主接口（109新、54既有定理、2既有定义），另10公开helper；新增公共定理总119。数据定义、class和instance由来源账本另列。

多对一64组，其中定理组62、定义复用2；进入定理的重复入口减少92。一对一93、一对多0、多对多4，拆分与helper成本明确，不用单一压缩率代替数学价值。

验证：325 core/root记录（323精确owner哈希复用、2本轮编译），306来源恢复、275使用例、745不同声明完整类型/公理审计、75数据打印体、5Books及旧证书体。无sorry/admit/新axiom，串行固定版本Lean，未运行lake build。全Books/剩余Optlib不在本批验证范围。

[原合同](farkas-source-4.13-contracts.json), [冻结计划](farkas-final-plan.json), [验证](farkas-final-validation.json), [独立审查](farkas-final-independent-contract-review.json)。

下一：ImageSubgradientClosed80来源：先保留real_liminf四数据与18基础项，canonical条件完备liminf桥，随后按真实依赖归并并推进闭图主接口
