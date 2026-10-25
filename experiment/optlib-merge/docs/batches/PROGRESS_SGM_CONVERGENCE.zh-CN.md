# SubgradientMethod全部八来源验收

实现提交 `705f4fed756bcd1ccc726297d5b107ec3d08fc57`；仅本地optlib-merge，无push。

最后0343恢复完成：1条显式轨道best-value收敛接口，非负步长、选定支持的沿轨道范数界、轨道比较值下界、a→0及Σa→∞。复用mathlib小量求和，允许零初段；不增加Complete、全局Lipschitz、单调步长或平方可和。结论仅为best目标值，不宣称迭代点或逐项值收敛。SubgradientMethod原8项均完整恢复并全部gate验收。

累计278/815来源验收；241原theorem/lemma→152主接口（106新、44既有定理、2既有定义），另10公开helper；新增公共定理总116。数据定义、class和instance由来源账本另列。

多对一58组，其中定理组56、定义复用2；进入定理的重复入口减少82。一对一86、一对多0、多对多4，拆分与helper成本明确，不用单一压缩率代替数学价值。

验证：322 core/root记录（320精确owner哈希复用、2本轮编译），278来源恢复、258使用例、690不同声明完整类型/公理审计、70数据打印体、5Books及旧证书体。无sorry/admit/新axiom，串行固定版本Lean，未运行lake build。全Books/剩余Optlib不在本批验证范围。

[原合同](subgradientmethod-source-4.13-contracts.json), [冻结计划](sgm-convergence-plan.json), [验证](sgm-convergence-validation.json), [独立审查](sgm-convergence-independent-contract-review.json)。

下一：ConicCaratheodory五来源：三个定义canonical表示、纯实模最小独立锥子族、保留空集零锥及最小基数
