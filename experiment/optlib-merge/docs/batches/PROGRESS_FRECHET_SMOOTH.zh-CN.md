# 点级光滑 Frechet 四来源归并验收

实现提交 `78bc9176fcbafd17cf3ff4171405dc61ed6df899`；仅本地optlib-merge，无push。

654/655/657/659四来源完整验收，归3新增公共定理，0定义/公开helper。一般实赋范空间点FDeriv刻画双侧支持，给出singleton与光滑平移；原Complete、梯度函数族与659全局逐点条件完整保留。657/659共享pointtranslation，659另依赖654支持与650加法；3单元13节点无环完整。3消费者包含无inner的normed dual、别处有尖点的abs(t-1)在0处平移、与先前quadratic梯度组合。331core中329复用，新owner/root、37旧umbrella及5Bookslegacy本轮重编，其余117旧证书保留；944type/axiom与96数据体完备。

累计410/815来源验收；351原theorem/lemma→223主接口（120新、101既有定理、2既有定义），另10公开helper；新增公共定理总130。数据定义、class和instance由来源账本另列。

多对一85组，其中定理组83、定义复用2；进入定理的重复入口减少121。一对一130、一对多0、多对多4，拆分与helper成本明确，不用单一压缩率代替数学价值。

验证：331 core/root记录（329精确owner哈希复用、2本轮编译），410来源恢复、317使用例、944不同声明完整类型/公理审计、96数据打印体、5Books及旧证书体。无sorry/admit/新axiom，串行固定版本Lean，未运行lake build。全Books/剩余Optlib不在本批验证范围。

[原合同](subdifferential-source-4.13-contracts.json), [冻结计划](frechet-smooth-plan.json), [验证](frechet-smooth-validation.json), [独立审查](frechet-smooth-independent-contract-review.json)。

下一：656/660向量limiting光滑singleton及平移：provided FDeriv梯度场与base处ContinuousAt，保留所有vector/value收敛见证；source660完整Minkowski恢复组合两个公共接口。其后最后三个非凸prox必要条件
