# ConvexFunction 合并验收进度

实现提交 `0d248c385620c4b3b6e73f2752b5e82286310759`；仅本地 optlib-merge，无 push。

本批全部16条原 theorem/lemma（含private helper）已完成五项来源gate及5个单元验收。
归并为6个公共主接口：5条新增、1条mathlib既有接口；5组多对一共减少10个入口，本批入口减少62.5%。

- 纯代数线性支持推出凸性，无拓扑、可微性假设。
- 点级导数下界保留只在该点可微；梯度作为同一连续线性泛函的Riesz表示。
- 一阶条件、单调配对和严格单调配对采用一般实赋范空间接口，不要求Hilbert、完备性或有限维。
- 四个路径证明辅助保持private；公共证明复用mathlib一维凸微分API，不移植原长证明。

累计116个原项验收：114条theorem/lemma与2个实例。114条原结论对应75个主接口（61新增、14既有），26个多对一组涉及64条原结论，减少38个重复入口；47组一对一、1组多对多，无新增公开辅助定理。全局仍有多对多，因此不直接报总体压缩率。

验证：286个core/root记录，116项恢复，40个使用示例，193个不同声明无省略类型和公理审计，3个教材消费者均通过。新增示例验证纯代数仿射函数凸性、边界驻点最优性、严格凸导数单射、平移平方范数严格凸性及梯度消费者。仅允许propext/Classical.choice/Quot.sound。其余Optlib和全部Books不在此回归范围。

[技术记录](convex-function-validation.json)、[独立审查](convex-function-independent-contract-review.json)、[冻结方案](convex-function-plan.json)、[原版完整类型](convexfunction-source-4.13-contracts.json)。此前批次证据保留原字节。

下一步为无约束最优性5项，优先canonical Fermat定理，删除公共接口中多余的全局梯度连续假设；然后对照既有LSmooth统一光滑性。
