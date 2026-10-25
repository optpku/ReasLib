# Subgradient完整41项验收

实现提交 `83cd2d06bfb6031db966681afd11a2a8ca870df2`；本地optlib-merge，无push。最后7原项与6单元全部gate通过；三批合计Subgradient41/41（37 theorem/lemma、4定义）。

最后7原结论→6主接口（3新定理、3既有定理），另1新公共helper：

- 两正标量来源归入任意域within集合等式，严格c>0；不加凸性/基点成员/Complete。
- 加法包含复用已有代数对偶/EReal接口；私有数值辅助复用mathlib顺序事实，仍保持private。
- Sum rule复用已有代数分解，新增独立支撑泛函连续性桥：f1点连续上下夹逼第一分量；第二分量=g−第一分量保持连续。核心无有限维、无Complete、无需f2连续，原向量恢复保留Complete。
- Norm-zero直接复用强对偶单位球，经Riesz等距映射恢复；abs零点继承单位区间，非零点由点导数singleton及sign公式恢复，无新norm包装。

累计202/815来源验收：187 theorem/lemma、3实例、10定义、2class。
187原结论→118主接口（92新、24既有定理、2既有定义），另4公开helper，新增公共定理总96。39组多对一进入定理减少63重复入口；2组定义复用、73一对一、2多对多另计。

验证：307core/root记录（302不变owner精确hash复用、5本轮编译），202来源恢复、106使用例、346不同声明完整类型/公理审计、18数据体、5Books及旧裸@证书体。10新使用例覆盖无Complete sum、f1点连续/无f2连续、正标量空域与域外点、abs正/负/零及零点非singleton。私有来源531审计体精确保留恢复文件前缀，实际内部名入日志。无sorry/admit/新axiom，未运行lake build，全Books/剩余Optlib不在本批范围。

[原合同](subgradient-source-4.13-contracts.json)、[冻结计划](subgradient-computation-plan.json)、[验证](subgradient-computation-validation.json)、[独立审查](subgradient-computation-independent-contract-review.json)。

下一MinimaClosed紧子水平集共享接口与Proximal实值桥，保持原全部ID及数据恢复义务。
