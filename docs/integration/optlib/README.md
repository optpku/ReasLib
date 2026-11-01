# Optlib来源记录

合库范围见[简要说明](../../../OPTLIB_MERGE.md)。固定输入为 `optsuite/optlib@5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3`。

[来源映射](source-map.json)保留全部815个原ID及其数学归宿，区分公共接口、组合恢复、正式私有证明与辅助声明处置。历史恢复路径与当前正式模块分别记录；其中指向 `experiment/` 的路径属于本地保存的开发证据，不是发布库的依赖。

完整账本、原陈述、恢复证书和验收运行证据继续保留在本地档案。原作者署名保留在模块中，来源许可与通知见 [LICENSES](../../../LICENSES/)；接口使用见[次微分指南](../../subdifferential.md)。

优化目录统一后的文件位置见[目录迁移记录](../optimization-layout.json)。迁移将原分析目录中的优化实现移入 `ReasLib/Optimization`，通用分析实现保留在 `ReasLib/Analysis`，不保留旧导入入口。来源映射中的历史位置、验收版本与校验值保留为历史证据。

优化模块进一步按职责拆分的对应关系见[内部组织记录](../optimization-internal-layout.json)。最新模块归属以来源映射的 `current_mathematical_destination` 为准；`canonical_target`、原 `mathematical_destination` 及历史验收字段继续保留固定版本记录。ADMM原有168项私有来源证明均保留，当前所属模块与校验值已更新。
