# Calculation 与 Lemmas 合并验收进度

本地实现提交 `9963ef97b1877833df91472a0edd67f338d23418`；唯一分支 `optlib-merge`，没有 push。

Calculation 67 项与 Lemmas 33 项共 **100 项已验收**，其中 **98 条 theorem/lemma 与 2 个实例**。固定原始 Lean 4.13 与目标 Lean 4.30 完整类型均已无省略导出，独立只读来源审查通过，五项来源 gate 和 14 个所需入库单元均已通过。

## 数学归并

累计 98 条原 theorem/lemma 对应 **69 个公共主接口：56 条新定理、13 条既有接口**。
21 个多对一组涉及 49 条来源，减少 28 个重复入口；另有 46 个一对一和 1 个 3→2 多对多组合复用，不给出误导的总压缩率。
Lemmas 新增 6 条定理；`HasGradientAt.sub` 是复用前批接口，跨批次只计一次。
两个实例恢复为 canonical NormedSpace 与 ordinary-product→L2 的 bounded linear map，不新增平行 instance，不混入定理归并数字。

例如：四个导数余项结论统一为一个任意标量/陪域的闭球 iff；四个梯度余项结论通过 Riesz 桥接统一为一个 iff；三个平方范数梯度结论统一为任意系数/中心公式；三个均值式统一为仅要求线段上梯度的接口，不增加连续梯度或非零方向条件。

## 验证

- 285 个 core/root 当前记录：278 个原有源文件精确 hash 复用，6 个新模块与根入口重新编译。
- 100 项原声明恢复，34 个使用示例（含复数、负/零系数、零方向、一般陪域及 BCD 的 toLp 可微消费者）。
- 171 个不同声明完整类型与公理审计，仅允许 propext、Classical.choice、Quot.sound；无 sorry/admit/新增 axiom。
- 3 个已有教材消费者重新编译。其余教材与尚未合并的 Optlib 不在本次回归范围。
- 串行 `lake env lean -DrelaxedAutoImplicit=false`，未运行 lake build。

[技术记录](lemmas-validation.json)、[独立来源审查](calculation-lemmas-independent-contract-review.json)、[完整原 Calculation 类型](calculation-source-4.13-contracts-full.json)、[原 Lemmas 类型](lemmas-source-4.13-contracts.json)。旧导出曾含 printer 省略，新补充证据修正该缺口，历史 JSON 未改写。

下一前沿为 ConvexFunction：先拆开纯代数支持超平面→凸性与分析一阶条件，再处理单调/严格单调配对，避免把 Hilbert 假设带到一般赋范空间接口。全库持续目标仍在进行。
