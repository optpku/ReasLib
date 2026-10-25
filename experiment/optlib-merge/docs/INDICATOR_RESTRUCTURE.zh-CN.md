# Indicator 调整与 Optlib 合库进度

仅在本地 `optlib-merge` 操作，未 push。实现提交为 `7245e7619167d8787b9905bce8ebaf004348b9e4`；其中数学实现提交为 `4bd41d575e5c025fd0736b28a39082f1ae5eeb7b`。

## 目录与模块

- `Optimization/Proximal/Indicator.lean` 聚合指标函数近端映射＝投影的一般接口，以及实区间／射线的截断公式。
- 纯区间成员关系放在 `Analysis/Real/Interval.lean`，原 `Proximal/Scalar/Interval.lean` 已移除；三个原声明的名字、完整类型和证明体保持。
- 新凸函数有界性定理写入已有 `Analysis/Convex/Continuous.lean`，并接入 `ReasLib` 标准入口，没有再拆一个单独小模块。

## 本批已验收的实际合库效果

| 原来源 | 归宿 |
| --- | --- |
| 0397 整球上界推出有界 | 新增一般 `ConvexOn.isBounded_image_ball_of_bddAbove` |
| 0398、0399 缩球 Lipschitz | 共用 mathlib `ConvexOn.exists_lipschitzOnWith_of_isBounded` |
| 0400、0402 局部上界推出局部 Lipschitz | 共用 `ConvexOn.continuousOn_tfae` |
| 0401、0404 局部上界／连续性 | 共用 `ConvexOn.continuousOn`，局部上界由闭小球紧性恢复 |
| 0403 有限维局部 Lipschitz | 复用 `ConvexOn.locallyLipschitzOn` |

8 条原 theorem/lemma 对应 5 个主接口：1 条新增、4 条既有，另无新增公开 helper。三组多对一各保留独立来源恢复；0399 分为“先有界、再缩球 Lipschitz”两个依赖职责，主目标仍只计一个。每条原完整合同保持，无新增 Complete 假设；0402 原有限维实例即使新证明不使用也保留。

## 验收结果

architecture-002 已通过精确独立审查并追加到 owner-revisions。352 个公共模块及入口记录（22 个受影响模块重新编译、330 个精确保留）；180 个来源证书、5 个使用证书、88 个教材消费者和194个前置模块、旧轨道恢复全部通过。282个教材模块各在两个模块根下验证。553 个旧完整类型和115个数据定义体保持，唯一新增为计划中的整球有界性定理。13项本批完整类型/公理审计通过，累计1037项；无新增公理或占位证明。

**累计455/815来源验收，385条原结论→249个主接口：131条新增主定理、116条既有定理、2个既有定义，另10条公开helper（新增公共定理总141）。91组多对一、4组多对多分别保留来源映射和恢复义务。** 本批8→5，其中1新4既有；三组多对一是实际数学接口复用，0399有两个依赖职责且主目标不重复计数。

原始815项身份和旧447项验收证据保持；历史registry前缀、合同和日志不可变。目录修改与新内容一并完成回归，不以局部编译代替验收。

## 记录与续跑

权威清单、单元及归并统计仍集中在 `/Users/chenyi/Desktop/ReasLib/experiment/optlib-merge/`。本批精确来源映射在 `docs/batches/finite-convex-plan.json`；验收检查点在 `docs/architecture-002-final-checkpoint.json`；后台实时状态在 `runtime/indicator/background-status.json`。执行器持有唯一锁，全部 Lean 检查串行，不运行 lake build。

`optlib` 后台续跑已恢复 ACTIVE，继续下一依赖前沿 Constrained_Problem；首先导出原版完整合同。预审已记录：Strict_Local_Minimum 原体实际比较为严格极大，IsLinear 实际允许仿射常数，原不等式为≥0；这些语义会保真恢复，不按名字静默纠正。

本检查点周额度已用79%；83%停止新证明，85%上限；未购买或重置额度，Fast当前状态未确认。
