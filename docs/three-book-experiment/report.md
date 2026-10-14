# 三书并行构建 ReasLib：结果与证明

2026-10-14。本批次已通过最终独立审计，并合入共同 ReasLib 的 `main`。验收提交为 [`f123035`](https://github.com/wl-ma/ReasLib/commit/f123035ea71ea5ff48f1706cb0b69831fa8078cd)。本仓库保持私有，供协作者共享。

## 实验做了什么

利用 M2F multibook 分支，从 ReasBook 已有形式化项目中，每书选取 100 项，平行处理候选，再依次整合到同一个 ReasLib。保持原 300 项清单和实验输出，恢复时复用已通过成果。配置上限为 24 个 worker、每书 8 个；这是并行上限，不代表全程都有 24 个活跃任务。

| 教材 | 通过 |
|---|---:|
| Lebl · 实分析 I | 100/100 |
| Beck · 一阶优化方法 | 100/100 |
| Tao · 分析 II | 100/100 |

成功表示该条目完成本批次整合与验收，不等于新增一个公共定理。按含有相应决策的条目统计：保留教材声明 261、保留局部辅助声明 33、复用现有库 23、提升到 ReasLib 11、移除冗余 3；一个条目可能包含多个决策。当前 `ReasLib/` 有 22 个 Lean 模块。

## 最终审计

- 严格条目验收与消费者编译均为 **300/300**；原四项试点重新验证 **4/4**。
- 独立冻结副本中，236 个选中源文件的依赖闭包共 **400 个模块全部重新编译通过**。
- 检查 **6,175 个声明、其中 4,826 个定理**；未发现未完成证明、未登记证明义务或非标准公理。
- 允许的公理为 `propext`、`Classical.choice`、`Quot.sound`；公理探针正常结束。
- 编译使用 `lake env lean`。实验副本修复了导入、模块布局、过长名称和下游引用等阻塞，本轮修复没有修改 M2F 代码或降低验收条件。

这些数字描述选定条目及其依赖，不是三本教材的完整独立验收。教材原文逐项语义对照、独立语义替换审计以及全仓库回归仍未完成。独立 Lebl 形式化任务属于 ReasLibSources，不在此批次范围内。

## 复核与交互展示

- [summary.json](summary.json)：结果汇总、版本与范围限制。
- [items.json](items.json)：300 项的来源文件、原声明、最终名称、处理决策。
- [audit.json](audit.json)：独立审计汇总、400 个模块的编译结果及源文件校验值。
- [timeline.json](timeline.json)：任务事件。
- [index.html](index.html)：300 格交互进度回放、条目详情及可搜索声明索引。

页面使用同目录的 `data.js`、`report.js`、`report.css`，完全离线运行，不载入外部脚本、不含凭据或原始模型会话。时间轴展示历史成功记录，最终审计是独立的验收步骤。

## 固定版本

- Lean：`4.30.0`；mathlib：`c5ea00351c28e24afc9f0f84379aa41082b1188f`。
- M2F multibook：`96e20bd662787b8bb83776cc502fd44e8c3044cf`。
- ReasBook 来源：`f9674e6420188b5921fdbff7917aaf0e10cfa8a0`。
- 原 300 项输入 SHA-256：`3504d344b2cdbb684c3b710464b54032002f8fdaec6328bd203675682f49f05c`。
- 审计快照 UTC：`20261014T070454Z`。来源许可证保留于 `experiment/SOURCE_LICENSE`。

近期协作继续采用统一清单与中央调度器：多人准备和验证材料，新输入进入后续批次，候选基于共同库最新版本验证后合入。不同机器的独立调度器自动共享队列仍需后续实现。

呈现方式参考 [Formalizing Hironaka’s Resolution of Singularities](https://resolution.org/post/formalizing-resolution-of-singularities)，将结果、过程与证明证据放在一起；本页所有实验数据均来自 ReasLib，不沿用参考项目的结论或规模。
