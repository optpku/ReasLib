# Optlib → ReasLib 本地合库验收结果

全部 **815/815 来源声明** 完成逐项恢复、依赖记录及五项 gate 验收；全部695条原 theorem/lemma 和120项原数据身份保留。最终本地验收链为 architecture-016，数学公共批次为 architecture-012 v7。

| 原来源类别 | 最终归宿 |
|---|---|
| 547条原 theorem/lemma | 343个公共主接口：146条新增公共定理、195条既有定理、2个既有定义 |
| 148条算法专用或逻辑中间结论 | 具名来源证明资源，保留完整证明与恢复证书，单列计数，不冒充公共压缩 |
| 120项定义/类/结构/实例 | 完整数据与表示运输：93 def、14 class、6 structure、7 instance |
| 公开辅助定理 | 11条；与146条新增主定理合计157条新公共定理 |

归并图中有107组多对一（覆盖288条原命题），另有6组一对多、20组多对多，均保留逐项来源映射及数学解释。不能把695条来源直接说成“合成343条”；343只统计547条公共映射来源的主接口，148条来源资源另计。

最后一批完成ADMM剩余191项与BCD53项。公共内容按主题组织：梯度链式、Fréchet拉回、一般求和与proper度量聚点连通性归入Analysis；近端下降/值收敛位于Optimization/Proximal；ADMM能量/势函数/联合收敛位于Optimization/Algorithms/ADMM；完整KL有限长核心位于Analysis/KurdykaLojasiewicz/Convergence。Optimization保持顶层数学主题，矩阵内容按既有Analysis/LinearAlgebra/Geometry数学归属组织。

新的KL接口统一了“充分下降＋相对斜率界＋KL不等式⇒有限长”。它只谈标量能量、非负步长和ENNReal斜率，无算法类、内积、完备或有限维要求。BCD严格分支直接调用该接口和紧集uniform KL，平台分支独立保留；最终同一极限点的临界性义务没有丢弃。ADMM两种松弛区间共用能量与势函数接口，最终三个坐标共用联合收敛接口；黄金分割上界、正索引范围、同一共同子列和新KKT重新定心均保持。

最终公共批次固定Lean4.30/mathlib，串行lake env lean：355个core/root记录，20个受影响模块及入口实际重新编译；全部既有来源证书、smoke、教材消费者的两种模块根、前置依赖和旧轨道合同完成统一回归。566条旧公共类型（原558条及补充核验的8条）及115个公共数据体完全保持，准确新增12条公共定理。4个单文件来源资源事务只新编译各自的具名叶证书与完整审计，原公共/Books/来源/context和日志逐字保留，没有重复宣称旧消费者重新执行。

累计实际记录：923项检查、1645个去重完整类型/公理审计、145个来源及表示数据体、411个使用例。未运行lake build，无sorry/admit/新增axiom。两位只读agent分别审查来源合同与最终接口/事务；v5的两处映射/字段依赖问题在v6修正，最终使用例与完整schema审计在v7完成，未放宽现有guard，旧中止/失败记录保留。

仅本地 optlib-merge；未push、未创建或更新远端分支/PR、未修改main或其他分支。当前周窗口已用52%，当前授权上限80%（最终连续状态记录为准）；没有主动重置、使用重置卡或购买额度。Fast已获授权，当前启用状态未确认。

逐项进度见MERGE_LIST.md；拆分、组合与依赖见MERGE_UNITS.md；归并数据见MERGE_STATISTICS.md。所有项目说明、账本、证书和日志均集中在experiment/optlib-merge。全库验收完成后停用optlib自动续跑。统计重生成的完整入口为 `python3 -B experiment/optlib-merge/tools/audit_expanded_owners.py --render`；它先核验跨事务模块的完整目录与真实声明锚点，再调用原统计工具。
