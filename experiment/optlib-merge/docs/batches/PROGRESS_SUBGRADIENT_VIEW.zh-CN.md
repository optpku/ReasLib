# 次梯度表示与零支持最优性验收

实现提交 `5b2f6c0bf6b71733d74cac324576b9b2f85ae0bf`；仅本地optlib-merge，无push。
20来源（16条theorem/lemma、4定义）及7单元全部验收；源文件其余21项仍待处理。

四个原定义分别统一到既有全域euclideanSubdifferentialAt及新within Riesz预像定义。正向公共接口不需完备性；原0502–0505四条Riesz桥的Complete条件完整保留。0504/0505独立集合隐参顺序变化已记录，按具名参数运输，不宣称裸多态顺序一致。

16原结论对应6主接口：4新定理、1既有定理、1既有定义。全域/within、iff方向与集合相等共享接口；0498/0526仅为定义展开，不计数学定理压缩。七个零支持最优性结论共享一个continuous-dual iff IsMinOn，去除不必要凸性/连续性/完备性/基点成员条件，覆盖空域和域外基点。

累计181/815来源验收：166 theorem/lemma、3实例、10定义、2class。166原结论→104主接口（83新、19既有定理、2既有定义），另3公共helper，新增公共定理总86。
35组多对一进入定理减少56重复入口，2组定义复用另计；63一对一、2多对多。数据登记累计9原定义，2新公共定义、1既有公共定义、1来源适配，独立于定理数。

验证：300 core/root记录（297不变owner精确hash复用、3本轮编译），181来源恢复、87使用例、310不同声明完整类型/公理审计、18数据打印体、5Books及旧裸@证书体。新增10例从ReasLib入口导入，覆盖空域、非空域外基点、半赋范、无完备性forward、逆Riesz及限制域。所有审计公理只含propext/Classical.choice/Quot.sound，无sorry/admit/新axiom；未运行lake build。全Books/剩余Optlib未列入本次编译范围。

[原合同](subgradient-source-4.13-contracts.json)、[计划](subgradient-view-plan.json)、[技术验证](subgradient-view-validation.json)、[独立合同审查](subgradient-view-independent-contract-review.json)。

下一0506–0519：congr/闭性/凸性/单调性、内点非空及singleton。优先复用全域既有owner，singleton用FirstOrder+Fermat，避免原长epsilon证明及不必要Complete。
