# Optlib 合库最新进度

仅本地 `optlib-merge`，未 push。最新验收 architecture-006，实现 `1b007f3ba424ad33f7d6836fd9156b13bdf57b36`。

**500/815 来源已验收；416 条原 theorem/lemma → 265 个主接口。** 其中131条新增主定理、132条既有定理、2个既有定义，另10条公开helper，累计新增公共定理141。所有815个来源身份及恢复义务保留，未完成315项不提前标merged。

最近9项全部复用既有公共接口，没有增加公共模块或定理：

| 来源 | 实际归宿 |
| --- | --- |
| 0771 | 可逆CLM的antilipschitz邻域逆像，结合norm趋零邻域；原v/hv/m保留 |
| 0776/0777 | 给定旧序列cone CQ后复用局部极小必要条件，不加入LICQ；原全域Differentiable保持 |
| 0778 | 一般Fintype单射求和，范围外零项消去，不新增优化专用辅助 |
| 0781/0783 | LinearCQ字段与inner交换表示桥，仿射常数b保持；仅表示提取，不夸称新数学定理 |
| 0782/0784 | 复用最早Calculation的HasGradientAt.add_const，与0555共享公共owner |
| 0779 | 既有mixed-Farkas经已验收Riesz桥、有限求和、非活动乘子零延拓及梯度规则组合为KKT；保持可行性、梯度0、乘子非负和互补性 |

0779允许任意domain，目标仅要求原全域Differentiable，不增加LICQ或domain=univ。它是mixed-Farkas的组合性复用，同时依赖zero-extension/sum/gradient规则，并非声称两命题同义。

3条新来源/使用/审计节点在v2计划下重新串行编译通过，新增16项完整类型/公理审计、6个使用检查；累计1104项去重类型/公理、382项使用检查。849条检查记录中846条旧记录在原context下精确保留；旧公共554类型与115数据体保持，没有冒称重跑Books。原合同审查、最终事务独立审查、六代owner历史链、八项manifest防篡改和归并统计通过。固定Lean/mathlib，未lake build，无sorry/admit/新增axiom。

v1最终审查指出新单元缺少statement/proof依赖边，未批准；记录保留在architecture-006-v1-dependency-review.json。修正六单元依赖分类与精确声明表后重新冻结v2、实际重编三节点、重新来源与最终审查批准。未改已接受父历史或数学陈述。

说明、权威账本和统计集中在桌面ReasLib的 experiment/optlib-merge。下一前沿：763核空间补基、767正交块单射、768逐行严格导数、769隐函数序列；770/772/773渐近链与774/775/780的LICQ主结论、785/786仿射CQ主结论仍待验收。

额度已实际刷新：新窗口resetsAt1793293773、已用0%；原窗口83%与reset标识均已变化，重置卡仍可用，助手未调用重置。现执行新及后续窗口40%已用上限、38%停止新证明。此前1秒reset时间抖动未误判刷新。绝不主动使用重置卡、触发重置或购买额度。Fast获授权但当前状态未确认。后台ACTIVE，继续按真实依赖推进；只在本地，不push。
