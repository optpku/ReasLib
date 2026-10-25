# 强凸性合并验收

实现提交 `2cb6d4e8d1ba44bc10c48c672668bb35a0672f61`；本地optlib-merge，无push。

8个来源结论与5个单元完成全部gate。

- 两个原结论只是既有StrongConvexOn定义的构造/消去，复用定义owner，单独分类，不当成新增或复用的一条公共定理。
- 唯一极小点直接复用StrictConvexOn.eq_of_isMinOn；保持正参数和两个点的域成员条件。
- 中心二次扰动推广到任意凸域、实参数和中心，无完备性；实际组合prox唯一性证明。
- 强单调性的两个方向与iff合为一个连续线性泛函导数版iff，三合一，无CompleteSpace且允许负/零参数。
- 强一阶支撑只需当前点导数，不再要求全域梯度场，无CompleteSpace。

三个新公共定理位于ReasLib/Analysis/Convex/StrongConvex.lean，依赖canonical strong-convex quadratic shift与已合并FirstOrder，不依赖GD/LSmooth/来源适配层。8项原合同各有恢复，源端完备性保留；0486正权重与0487非负权重的区别分别检查。

累计149/815项验收：143条theorem/lemma、3实例、1定义、2class。
143条原结论对应92个主接口：74新公共定理、17既有公共定理、1既有定义。
32组多对一中，31组进入公共定理（减少46个重复定理入口），1组是定义构造/消去复用；56组一对一、2组多对多，无新增公开helper。定义复用不计为定理归并成果。

验证：294个core/root记录（292精确源码哈希复用、2模块本轮编译）；149来源恢复、62使用例、252完整类型/公理审计；5教材消费者及旧裸@轨道证书体。增量保留证据要求旧owner/证书/日志哈希不变；4个导入公共根的旧smoke重新编译。无sorry/admit/新axiom，未运行lake build。全Books与剩余Optlib不在本批编译范围。

[原完整合同](stronglyconvex-source-4.13-contracts.json)、[接口与DAG](strong-plan.json)、[技术验证](strong-validation.json)、[独立合同审查](strong-independent-contract-review.json)。

下一强凸GD：先梯度配对下界，再双点一步收缩及显式轨道几何率；极小点梯度零复用Fermat。不能额外假设m≤L，零维空间允许m>L；保留原L-m两分支。
