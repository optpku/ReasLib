# 紧子水平集极小点验收

实现提交 `cb717e926d41b9a9dd991ad577ba49284f307630`；仅本地optlib-merge，无push。
0706/0707两原结论归并为一个公共结论：lsc函数只要一个子水平集非空且紧，就有非空且紧的全域极小点集。
核心只需TopologicalSpace E与LinearOrder F；去除原CompleteLinearOrder、DenselyOrdered、F拓扑与E/F第一可数性，因此能直接供实值ℝ近端目标使用。原两个恢复完整保留全部原假设。
证明复用mathlib紧集lsc极小值和闭子集紧性，消除原序列/sInf/epigraph依赖。0705私有infimum及0708/0709 strict-quasi仍pending，未因不再作为证明依赖而取消来源义务。

累计204/815原项验收：189 theorem/lemma、3实例、10定义、2class。
189原结论→119主接口（93新、24既有定理、2既有定义），另4公开helper，新增公共定理总97。40组多对一进入定理减少64重复入口；2组定义复用、73一对一、2多对多另计。

验证：308core/root记录（306精确hash复用、2本轮编译）、204来源恢复、110使用例、349完整类型/公理审计、18数据体、5Books与旧证书体。新增4例覆盖无F拓扑的泛线性序、实值和自然数；无sorry/admit/新axiom，未运行lake build。全Books/剩余Optlib不在本批范围。

[原5合同](minimaclosedfunction-source-4.13-contracts.json)、[冻结计划](minima-compact-plan.json)、[验证](minima-compact-validation.json)、[独立合同审查](minima-compact-independent-contract-review.json)。

下一Proximal9项：2实值定义接入现有EReal prox，unique与四类变换优先复用canonical结果。原20完整类型与5数据体已经固定Lean4.13导出。
