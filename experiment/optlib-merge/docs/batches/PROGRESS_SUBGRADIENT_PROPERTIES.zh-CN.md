# 次梯度结构性质、非空与singleton验收

实现提交 `03792bd32fa9d9f15262c90caa2ffe202c577b78`；仅本地optlib-merge，无push。14来源与8单元全部gate通过；Subgradient累计34/41，其余7项仍待处理。

14原结论→8主接口（6新定理、2既有定理），无新增公开helper或定义。

- 四条congr归为一条连续对偶within congr，准确保留域外基点值条件。
- 全域closed/convex直接复用既有EReal强对偶接口，经连续/线性Riesz原像恢复。新within closed使用闭半空间交，convex使用非负凸组合，均无f正则性和基点成员要求。
- 单调性推广到同一域内两个支持泛函的配对，明确双方基点都在域内。
- 两非空结论通过已有Banach存在性+Riesz运输共享一点连续within接口；原Set.Nonempty与subtype Nonempty分别恢复，未加假设。
- 三singleton结论归到一般赋范空间连续对偶接口，只需点导数与内点凸性。FirstOrder给存在，Fermat用于f减支持泛函给唯一；核心无需Complete，原Hilbert恢复保留它。

累计195/815来源验收：180 theorem/lemma、3实例、10定义、2class。
180原结论→112主接口（89新、21既有定理、2既有定义），另3公共helper，新增公共定理总92。38组多对一进入定理减少62重复入口；2组定义复用、68一对一、2多对多另计。数据定义整理与定理分列。

验证：303 core/root记录（299不变owner精确hash复用、4本轮编译），195来源恢复、96使用例、332不同声明完整类型/公理审计、18数据体、5Books及旧裸@证书体。9新使用例从ReasLib入口导入，覆盖半赋范、空域、域外基点、无Complete singleton和点连续存在性。无sorry/admit/新axiom，未运行lake build，全Books/剩余Optlib未列入本批。

[原41合同](subgradient-source-4.13-contracts.json)、[计划](subgradient-properties-plan.json)、[验证](subgradient-properties-validation.json)、[独立审查](subgradient-properties-independent-contract-review.json)。

下一0528–0534：缩放/加法、私有数值辅助、sum rule与norm/abs；sum rule必须审查连续与代数对偶桥，不把原无限维结论误收缩到有限维。
