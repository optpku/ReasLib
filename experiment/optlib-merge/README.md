# Optlib → ReasLib 整合记录

原Optlib全库合并已验收，后续持续打磨当前暂停。数学内容位于仓库根目录的 `ReasLib/`；本目录保存来源、恢复与验证记录。

## 阅读入口

- [当前状态](CURRENT_STATUS.md)：已验收版本、待收尾工作和近期改进。
- [来源清单](MERGE_LIST.md)：815项原声明及数学归宿。
- [归并统计](MERGE_STATISTICS.md)：复用、归并、拆分与后续改进。
- [整合单元](MERGE_UNITS.md)：439个单元及依赖摘要。

## 数学组织

- `Analysis/Calculus`：梯度、光滑性、Fréchet及limiting次微分。
- `Analysis/Convex`：凸分析、凸次微分与分离。
- `Analysis/KurdykaLojasiewicz`：KL条件、有限长度和定量率。
- `Optimization`：问题、约束、最优性、对偶、近端与算法。
- `LinearAlgebra/Matrix` 与 `Analysis/Matrix` 分别处理矩阵代数与矩阵分析。

## 记录与复现

固定Lean4.30.0及mathlib `c5ea00351c28e24afc9f0f84379aa41082b1188f`；只串行执行 `lake env lean`，不使用 `lake build`。操作约束见[AGENTS](AGENTS.md)。

`docs/` 保存机器账本、完整合同和检查点，`tests/` 保存恢复与使用例，`tools/` 保存验证程序。`runtime/` 是本地忽略的运行证据，不随Git提交；它也包含仍被历史验收链引用的大型导出。

旧说明的原字节与文件摘要保留在[历史压缩归档](docs/history/explanations-pre-049.tar.gz)；以当前入口为准，避免把旧进度或旧额度当作当前状态。

大型派生验证JSON以无损[压缩包](docs/history/validation-snapshots.tar.gz)保存，[索引](docs/evidence-index.json)记录原路径与SHA256。需要原JSON时执行 `python3 experiment/optlib-merge/tools/restore_evidence.py`；先检查可加 `--verify-only`。恢复结果受Git忽略规则管理。

完整旧Git历史保留在本机 `runtime/docs-publication-049/optlib-merge-prepublication.bundle`，可用 `git bundle unbundle`恢复旧对象（不改任何分支）。这不是完整历史重验的全部输入：旧验证还依赖本地保留的 `runtime/`证据；新克隆不能仅凭JSON恢复工具重现这些证据。当前数学可按固定Lean/mathlib进行编译。
