# Banach连续对偶支持基础验收

实现提交 `afd503747fd86092afd377643e2a3c491c0cc765`；本地optlib-merge，无push。
9来源（4 theorem/lemma、5定义）与6单元全部gate通过。

- 四个原全域/within支持谓词与集合统一到一个subdifferentialWithinAt定义，保留半赋范空间范围、空域支持全集和域外基点。
- 已有subdifferentialAt与新within全域视图有精确相等桥，连续对偶与代数对偶/EReal通过既有owner桥接；旧文件/签名不动。
- 拓扑interior结果只需当前点连续，并推广到任意拓扑空间；frontier只需点属于域，不需连续或内点；strict-open直接复用isOpen_lt。
- 支持存在性只需当前内点连续。分离泛函通过连续乘积注入与数乘保持连续，凸集closure(interior epi)=closure epi直接延伸支持不等式，替代原两组长序列及代数对偶重建。

本批3个新公共主定理、1个既有主定理；另2条公共helper（membership与univ桥）、1个新公共定义。5个原定义保留原body及5个桥接证书。Epi仅保留来源层literal-set适配，没有平行公共alias。定理、定义及helper成本分别记录。

完整类型独立复核通过；0352独立NormedSpace隐参顺序交换在证据中明确记录，按具名参数作数学合同运输，不宣称裸多态binder完全相同。

累计161/815项验收：150条theorem/lemma、3实例、6定义、2class。
150条原结论→98公共主接口（79新、18既有定理、1既有定义），另3 public helpers；新增公共定理总82，新公共定义本批1。
31组多对一进入公共定理减少47个重复入口；1组定义复用、62组一对一、2组多对多另计。数据整理单列本批4定义→1公共定义和1个literal来源定义，不混入定理压缩数字。

验证：298个core/root记录（294精确owner哈希复用、4本轮编译），161来源恢复、5个新增定义桥/6定义打印体、77使用例、279不同声明完整类型/公理审计、5Books及旧裸@证书体。新增7例从公共ReasLib入口导入，覆盖任意拓扑、空域、非空域外基点、半赋范、点连续与既有EReal接口。无sorry/admit/新axiom，未运行lake build，全Books/剩余Optlib不在本批编译范围。

[原完整合同与定义体](banach-source-4.13-contracts.json)、[接口与DAG](banach-plan.json)、[技术验证](banach-validation.json)、[独立审查](banach-independent-contract-review.json)。

下一Subgradient先做0494–0505与0520–0527：Riesz/within表示桥和零支持最优性，再congr/闭性/凸性/单调性；singleton用点Fermat，sum rule独立审查连续/代数对偶运输。
