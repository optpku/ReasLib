# ReasLib

从已有教材形式化项目持续构建的共同 Lean 定理库。使用 M2F multibook 分支在同一调度器内并行处理多本教材，候选经过检查后依次整合。本仓库保持私有，供协作者共享；教材的独立补全项目保存在 ReasLibSources。

## 三书实验 · 2026-10-14

Lebl 实分析 I、Beck 一阶优化方法、Tao 分析 II，各选取 100 项：**300/300 通过严格验收与编译，最终独立审计通过，结果已合入 main**。

![三书实验概览](docs/three-book-experiment/overview.svg)

- [实验报告与计费口径](docs/three-book-experiment/report.md)
- [交互展示页](docs/three-book-experiment/index.html)：克隆后在浏览器直接打开，支持历史回放、条目查看与搜索，无需后台服务。GitHub 文件页面不执行 HTML。
- [精确汇总](docs/three-book-experiment/summary.json) · [300 项来源索引](docs/three-book-experiment/items.json) · [独立审计证据](docs/three-book-experiment/audit.json)
- [已验收代码提交](https://github.com/wl-ma/ReasLib/commit/f123035ea71ea5ff48f1706cb0b69831fa8078cd)

独立审计覆盖 236 个选中源文件及 400 个依赖模块，检查 6,175 个声明、其中 4,826 个定理，未发现未完成证明或非标准公理。版本统一为 Lean 4.30.0。

三书已记录 **1,482,836,614 token**，供应商标准价估算 **$144.96**；原四项试点另计 **$3.09**。历史仍有 307 个无用量会话、1,687 条响应未核实实际模型，因此是已知估算而非完整账单。

本批次每书 100 项，不代表三本教材全覆盖。成功包括复用、保留局部声明和提升通用内容，不等于新增 300 个公共定理。教材原文语义对照和全仓库回归另行推进。

## 来源与边界

教材来自 ReasBook，版本与来源校验值见实验报告；原来源许可证保留于 [experiment/SOURCE_LICENSE](experiment/SOURCE_LICENSE)。早期两书四项试点说明见 [历史记录](docs/initial-pilot.md)。

凭据、原始模型会话、编译缓存与临时候选不进入仓库。不同机器的独立调度器暂不自动共享队列；协作者通过统一清单准备输入，由中央调度器分批整合，候选基于共同库最新版本验证后合入。
