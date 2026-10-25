# Optlib → ReasLib 合库项目

> 当前：累计571/815验收；471恢复=463公共来源→297主接口+8来源资源。[最新进度](docs/ADMM_CALCULUS.zh-CN.md)。仅本地 `optlib-merge`，不push。

本项目的说明、进度、来源记录、验证证据和辅助工具统一放在本目录。
唯一工作分支为 `optlib-merge`，当前仅本地操作。

| 入口 | 内容 |
| --- | --- |
| [持续后台推进](CONTINUOUS_MERGE.md) | 全库持续目标、后台续跑与本地操作边界 |
| [MERGE_LIST.md](MERGE_LIST.md) | 每个原声明的目标接口、核验进度和完成状态 |
| [MERGE_STATISTICS.md](MERGE_STATISTICS.md) | 原结论与公共定理数量对比、每组多对一对应及合库意义 |
| [MERGE_UNITS.md](MERGE_UNITS.md) | 原声明拆分、归并与入库单元 |
| [MERGE_ORDER.md](MERGE_ORDER.md) | 按依赖推进的顺序 |
| [最新进度](docs/ADMM_CALCULUS.zh-CN.md) | 累计571项与ADMM基础35验收 |
| [详细方案](docs/README.zh-CN.md) | 合库原则、固定输入与验收标准 |
| [工作规则](AGENTS.md) | 分支边界和本项目执行约束 |

## 目录

```text
experiment/optlib-merge/
├── README.md / AGENTS.md / NOTICE
├── MERGE_LIST.md / MERGE_UNITS.md / MERGE_ORDER.md / MERGE_STATISTICS.md
├── docs/       # 方案、权威账本、原始合同、批次证据
├── tools/      # 清单生成、扫描及验证脚本
├── tests/      # 原声明恢复证明和实际使用检查
├── runtime/    # 日志和临时验证结果，Git 忽略
└── relocation.json
```

公共数学实现位于仓库的 `ReasLib/`，使用者通过正常的 ReasLib 模块导入。
根目录 AGENTS.md 和 NOTICE 仅保留共享规则、许可及本目录入口。

## 维护命令

在仓库根目录运行：

```sh
python3 experiment/optlib-merge/tools/merge_list.py
python3 experiment/optlib-merge/tools/check_merge_statistics.py
python3 experiment/optlib-merge/tools/check_architecture.py
python3 experiment/optlib-merge/tools/check_owner_revision_integrity.py
```

上面的清单命令也会生成归并统计：`MERGE_STATISTICS.md` 与 `docs/merge-statistics.json`。

来源 4.13 导出使用已准备好的隔离来源环境：

```sh
python3 experiment/optlib-merge/tools/check_source_file.py /path/to/source-project /path/to/Optlib Optlib/Differential/Lemmas.lean
```

## 历史证据

`docs/batches/*.json`、原始 inventory 和来源源码快照保持迁移前的字节及摘要。
其中旧路径描述当时提交的检查环境；迁移对应见 [relocation.json](relocation.json)。
当前账本、脚本和文档链接使用新路径，历史检查不因移动文件而自动提升验收状态。

迁移检查已通过：52 项恢复证明、15 个使用示例、3 个教材消费者与 67 项原始类型导出。
详细记录见 [迁移验证](docs/relocation-validation.json)。

## 当前实现范围

累计447项验收，377原结论→244主接口；10公开helper另计，新增公共定理总140。
263单元已验收；本轮仅完成目录与模块整理、当前 owner 映射及重新验证，未启动下一数学批次。候选前沿仍为有限维凸函数8来源。恢复合库须有用户指令；未经明确新授权不推送。




[当前合库批次](docs/ACTIVE_BATCH.zh-CN.md)：815项原声明均已有编译恢复，最后244项与11个公共定理整批验收中，权威已验收571/815。
