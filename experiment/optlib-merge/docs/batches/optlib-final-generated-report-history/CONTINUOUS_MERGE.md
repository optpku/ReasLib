# Optlib 全库持续合并：后台执行约定

当前状态：**用户已明确恢复持续合库，当前唯一执行器正在本地验证**。
2026-10-22 用户同意按 Indicator/projection 主题调整后继续 Optlib merge。
最新已接受基线 architecture-011 v4、571/815；ADMM基础35，471恢复=463公共来源→297主接口+8来源资源。
后台 `optlib` 已恢复 ACTIVE；串行验证执行器持有唯一锁，续跑先检查其状态，避免重复并发。
周额度已实际刷新：新窗口1793293773已用15%，现按40%上限/38%停止新证明；助手未调用重置，重置卡仍可用。最新人类授权：本窗口95%停止新证明、97%上限（剩3%）；实际自然刷新后38%停止新证明、40%上限。绝不主动用重置卡、购买或触发重置；Fast当前状态未确认。

## 操作边界

- 固定目录 `/Users/chenyi/Desktop/ReasLib`，唯一分支 `optlib-merge`。
- 只允许本地编辑、验证及提交；未经人类用户后续明确允许，不 push，不创建/更新远端分支或 PR，不修改 main 或其他分支。
- 说明、账本、归并统计、证书及临时日志集中在 `experiment/optlib-merge/`；公共数学内容位于 `ReasLib/`。
- 按真实声明依赖推进，优先 canonical 复用、合理抽象和拆分，统一接口。保留全部来源 ID、原完整陈述和恢复义务。
- 串行使用固定版本 `lake env lean` 和项目编译选项，不运行 lake build。公共成果无 sorry/admit/新增 axiom。

## 持续执行与记录

每轮从最新 Git、账本和验证证据恢复进度，选择依赖满足的声明继续。每个可审查检查点同步更新 merge-list.json、integration-units.json、merge-effects.json 及生成的 MERGE_LIST.md、MERGE_UNITS.md、MERGE_STATISTICS.md，保存本地提交，随后自动推进下一项。
检查点用于恢复工作，不是等待用户再次输入的停点。局部困难先登记，可先推进其他依赖满足的项，不丢弃失败来源记录。

分别报告原 theorem/lemma 数、不同公共目标、新增/既有接口、多对一/一对多/多对多、公开辅助定理及来源恢复证据。只有五项来源 gate 与所需子单元验收通过才标 merged，不将已实现冒充最终验收。

## 启动检查点

起始提交 `7c72596`：Calculation 67/67 目标版本恢复、23 个使用检查、120 项公理审计和 3 个教材消费者通过；50 条新增、3 条既有公共接口。跨版本合同最终复核待完成。
下一前沿：Differential/Lemmas 的 33 项；随后沿凸性、最优性、光滑性、GD 及其余 Optlib 的真实依赖继续。

尊重用户后续暂停或取消指令；全库验收后完成持续目标并停用后台续跑。

## Usage ceiling — latest authorization

2026-10-22用户明确授权：当前窗口可用到剩余3%（已用97%）；实际自然刷新后继续，新窗口最多已用40%。保留2个百分点收尾，即当前95%／新窗口38%停止启动新证明，在97%／40%以内保存已验证检查点。新窗口及后续自然刷新窗口沿用40%上限，除非用户另行改变。

以get_usage_limits确认窗口身份/重置时间及额度实际重启，状态保存在docs/continuous-execution.json；当前授权窗口resetsAt1793083511、10080分钟，最新81%已用。不得仅凭日期经过或小幅百分比变化假定刷新。禁止主动使用任何重置卡/重置credit、购买额度或触发重置。到限时heartbeat仅低频只读检查额度，确认自然刷新后按40%政策恢复，不重复报告无变化。此授权取代下文历史85%/83%规则；Fast获授权但未确认开启。

## 最新验证检查点

Calculation/Lemmas 100 个原项已完成全部 gate 与14单元验收，累计98条结论→69个主接口。下一前沿 ConvexFunction，见 README 最新进度。

最优性检查点：累计121原项验收，118结论→77主接口；下一LSmooth。见README最新进度。

LSmooth检查点：累计131原项验收，128结论→83主接口；下一GD。见README最新进度。

GD检查点：累计141原项验收，135结论→87主接口；下一StronglyConvex。见README最新进度。

强凸性检查点：累计149原项验收，143结论→92主接口（74新定理、17既有定理、1定义）。下一强凸GD。

强凸GD检查点：累计152原项验收，146结论→94主接口，另1公开helper。下一BanachSubgradient。

Banach检查点：累计161原项验收，150结论→98主接口，另3公开helper，数据定义另计。下一Subgradient。

次梯度表示检查点：累计181原项验收，166结论→104主接口；下一0506–0519。

次梯度性质检查点：累计195原项验收，180结论→112主接口；下一0528–0534。

Subgradient完整检查点：累计202原项验收，187结论→118主接口；下一MinimaClosed/Proximal。

紧子水平集检查点：累计204原项验收，189结论→119主接口；下一Proximal。

近端关系与变换canonical复用验收检查点：累计213来源验收；下一Proximal其余11项：存在紧性、三choice数据适配及KKT。

Proximal完整20来源验收检查点：累计224来源验收；下一MinimaClosed剩余私有infimum与严格拟凸定义及唯一性，随后ProximalGradient。

MinimaClosed完整5来源验收检查点：累计227来源验收；下一ProximalGradient显式轨道、一步potential与收敛率，保留15字段来源类及LASSO形状消费者恢复。

ProximalGradient完整2来源验收检查点：累计229来源验收；下一NesterovSmooth的一般权重一步估计和累计率，保持十二字段来源数据及PNat边界。

NesterovSmooth完整3来源验收检查点：累计232来源验收；下一NesterovAccelerationFirst可变步长与固定步长两率归并、数据保真及共享加权potential累积。

NesterovAccelerationFirst完整5来源验收检查点：累计237来源验收；下一NesterovAccelerationSecond混合点梯度与辅助近端一步估计，复用既有加权scalar累积及五来源数据恢复。

NesterovAccelerationSecond完整5来源验收检查点：累计242来源验收；下一ADMM Inv_bounded八引理canonical复用，优先消除多余满射与常数乘积证明链。

ADMM Inv_bounded完整8来源canonical验收检查点：累计250来源验收；下一ADMM Scheme强存在性、恒真唯一性来源适配、一般连续对偶增广Lagrangian与KKT表示桥。

ADMM Scheme完整5数据来源验收检查点：累计255来源验收；下一LASSO矩阵/坐标prox canonical复用、通用CLM平方范数梯度及17字段到PG15字段传输。

LASSO六基础来源canonical验收检查点：累计261来源验收；下一LASSO通用CLM平方范数梯度、线性梯度及两项凸性，继而坐标prox和17字段到PG传输。

LASSO五分析来源统一接口验收检查点：累计266来源验收；下一LASSO坐标soft-threshold近端，再恢复17字段结构和向PG15字段显式传输及收敛率。

LASSO坐标软阈值近端来源验收检查点：累计267来源验收；下一LASSO原17字段结构到精简数据的Equiv、向PG15字段显式传输与最终收敛率。

LASSO全部15来源验收检查点：累计270来源验收；下一待额度条件允许后，从SubgradientMethod八来源的真实依赖审查恢复；当前不启动新证明。

## 历史额度停止检查点（已由新授权恢复）

2026-10-21：周窗口已用48%，已停止启动新证明并暂停 optlib heartbeat，防止续跑反复消耗额度。最后一组在触发前已完成数学恢复编译，随后仅完成回归审计、独立验收和本地账本保存。没有购买或重置额度。

累计270/815来源全部gate验收，LASSO15/15完成；234原theorem/lemma对应148主接口（103新、43既有定理、2既有定义），另9公开helper。319core/root记录、270恢复、245使用检查、666完整type/axiom、69数据体、5选定Books和旧轨道体通过。未运行lake build、无sorry/admit/新增axiom，未push。

下一恢复位置为 Optlib/Algorithm/SubgradientMethod.lean 的八项，尚未启动新证明。此处48%停止条件为历史授权；2026-10-21用户已明确改为总已用85%，83%停止新证明。全库目标仍未完成。

## 当前恢复授权

用户明确回复“用到剩余15%，总已用到85%”。从本地54e9621、270/815来源检查点继续；83%停止启动新证明，预留2个百分点收尾，绝不购买或重置额度。48%旧停止条件已撤销，其他本地分支/no-push/完整恢复/编译要求保持。当前运行时get_goal未注册原生goal，连续性由本任务和已恢复的heartbeat承担。

次梯度范数界与Lipschitz三来源验收检查点：累计273来源验收；下一SubgradientMethod九字段来源类、无class的一步与累计potential以及三种有限步率。

次梯度三有限步率及九字段来源类验收检查点：累计277来源验收；下一SubgradientMethod最后递减步长best-value收敛：复用mathlib小量求和，保留无Complete及不要求平方可和。

SubgradientMethod全部八来源验收检查点：累计278来源验收；下一ConicCaratheodory五来源：三个定义canonical表示、纯实模最小独立锥子族、保留空集零锥及最小基数。

ConicCaratheodory五来源验收检查点：累计283来源验收；下一ClosedCone七来源：一般Hausdorff实TVS有限锥闭性，系数span表示、单调性与有限分解canonical复用。

ClosedCone全部七来源验收检查点：累计290来源验收；下一Farkas16来源：先0381–0391 canonical表示与私有辅助，再有限混合生成表示/闭性，最后连续对偶证书版主结论及Euclidean恢复。

Farkas前十一来源canonical及私有辅助验收检查点：累计301来源验收；下一Farkas0392–0395混合有限生成表示/闭性：FG.restrictScalars与finite-generating-family，真恢复Nat生成族并复用Closed。

Farkas混合生成表示与闭性四来源验收检查点：累计305来源验收；下一Farkas最后0396：一般局部凸实TVS连续对偶证书等价，Euclidean向量证书仅在来源层通过Riesz恢复。

Farkas全十六来源与连续对偶主接口验收检查点：累计306来源验收；下一ImageSubgradientClosed80来源：先保留real_liminf四数据与18基础项，canonical条件完备liminf桥，随后按真实依赖归并并推进闭图主接口。

ImageSubgradientClosed尾下确界十八来源验收检查点：累计324来源验收；下一ImageSubgradientClosed按真实依赖继续：闭图主结论和已满足依赖的内积/上界八项可直接复用连续对偶闭图；其余choice子列/liminf运算原数据继续保留。

连续对偶闭图与八来源验收检查点：累计332来源验收；下一ImageSubgradientClosed0435–0447依赖已满足的liminf保序/加法13项：原加法数据体与上界条件保留，canonical liminf monotonicity/addition；随后返回choice子列及余下数据链。

liminf保序与加法十三来源验收检查点：累计345来源验收；下一ImageSubgradientClosed0423–0434：近似下确界、倒数极限与选择子列；原Aφ递归choose及0/后继行为精确保留，随后LSC/普通极限及末尾数据链。

原递归选择与子列十二来源验收检查点：累计357来源验收；下一ImageSubgradientClosed0448–0462：LSC事件运输、复合序列与普通/常值liminf；四原数据体保留，使用条件完备实数Filter.le_liminf_iff及已有桥。

LSC与普通常值极限十五来源验收检查点：累计372来源验收；下一ImageSubgradientClosed0469–0482最后14来源：原fx/gy两数据及liminf辅助不等式归宿，按已有支持/普通极限/LSC/加法统一复用，不倒调已验收闭图造成循环。

ImageSubgradientClosed全部八十来源验收检查点：累计386来源验收；下一QuasiConvexFirstOrder唯一0485子水平集切锥canonical复用，再GradientDiv六来源以标量倒数导数+链式法则替代原冗长epsilon辅助链。

拟凸一阶条件canonical切锥接口验收检查点：累计387来源验收；下一GradientDiv六来源：绝对值/除法/倒数反序与代数消去canonical复用，梯度倒数经scalar inverse derivative及链式法则直接恢复。

GradientDiv canonical integration检查点：累计393来源验收；下一Differential/Subdifferential641/642/646:continuous-dual Frechet epsilon interface,vector preimage without completeness,originalEReal residual/liminf definitions and complete equivalence proof;do not identify vector limiting with dual limiting without CompleteSpace。

非凸 Frechet 基础接口及原 liminf 定义等价验收检查点：累计396来源验收；下一非凸基础八项643/644/645/647/650/651/652/653：加法、含零非负缩放、局部极小zero及保留向量/函数值序列的limiting定义与常序列包含；domain/critical仅原数据适配，不造平行公共别名。

非凸基本规则与向量 limiting 八来源验收检查点：累计404来源验收；下一648凸Fréchet到全域支撑dual集合桥与649反函数支撑唯一性：epsilon凸扰动经canonical局部到全域，私有zero集合复用既有Singleton，不增加Inner/Complete或公共helper；随后点级smooth平移与梯度/近端规则。

凸 Fréchet 集合桥及相反支撑唯一性验收检查点：累计406来源验收；下一654/655/657/659点可微接口：dual derivative iff双侧支持、point singleton与smooth sum平移；4原项归3新定理，来源Complete/global梯度参数仍完整保留。随后limiting smooth与非凸近端必要条件。

点级光滑 Frechet 四来源归并验收检查点：累计410来源验收；下一656/660向量limiting光滑singleton及平移：provided FDeriv梯度场与base处ContinuousAt，保留所有vector/value收敛见证；source660完整Minkowski恢复组合两个公共接口。其后最后三个非凸prox必要条件。

向量 limiting 光滑规则验收检查点：累计412来源验收；下一最后三个非凸prox必要条件658/661/662，共享canonical prox[f.toEReal]的Frechet必要条件，再用651正逆缩放和647limiting包含恢复；保留原Complete，完成Subdifferential22/22后进入KL。

三个非凸近端必要条件归并验收检查点：累计415来源验收；下一KL20来源：先663–666三元值图闭包与序列值收敛，再673/675/676/679/680/681纯canonical/来源data，随后统一desingularizer、标量目标+slope KL、非临界下界与紧集uniformization。

KL三元值图闭包与canonical基础十来源验收检查点：累计425来源验收；下一667/668/674统一五字段KL消奇异函数、严格正性与任意正斜率/半径线性构造；随后669/670/671/672合同保持、一般目标+slope KL及677/678非临界下界，最后682紧集uniformization。

KL消奇异函数统一接口验收检查点：累计428来源验收；下一669/670/671/672保持不同KL合同，670抽象为一般拓扑标量目标与ENNReal slope；677/678由三元闭包补集球给非临界正下界和线性KL。随后682一般度量紧集uniformization。

一般KL斜率接口与非临界点验收检查点：累计434来源验收；下一682一般PseudoMetricSpace标量目标+slope紧集uniformization：canonical有限邻域子cover/thickening、inf半径、私有有限和desing与ENNReal保序；source toReal邻域在u∈Ω后运输。完成KL20/20后L1与有限维凸函数的canonical前沿。

KL紧集一致化及全文件验收检查点：累计435来源验收；下一L1Space12来源：三具体l1/f/σ数据按WithLp双向表示迁移且保留finBasis范数权重；basis作用/坐标/范数/单射canonical复用；693抽为纯实模有限非空signed-combination凸包定理。随后有限维凸函数8来源canonical前沿与整球上下界。

L1空间十二来源及纯实模凸包接口验收检查点：累计447来源验收；下一按用户要求暂停合库与后台续跑，先审查Optimization、Analysis/Matrix的数学归属、依赖层级和模块粒度；未启动下一数学批次。恢复后的候选前沿为有限维凸函数8来源。。

## 用户暂停检查点（历史，已由恢复指令取代）

L1Space十二来源验收完成：447/815；377原结论→244主接口，另10公开helper。公共Lean实现未在架构审查中改动。下一有限维凸函数仅留来源准备，不是已实现内容。目录审查见 `docs/ARCHITECTURE_REVIEW.zh-CN.md`。上方历史段落中的自动推进约定在用户暂停期间不执行。

## 目录整理检查点

本轮结构事务 architecture-001 已验收，见 `docs/ARCHITECTURE_RESTRUCTURE.zh-CN.md`。当前 owner 与编译基线见 `docs/owner-revisions.json` 和 `docs/architecture-001-validation.json`。447/815 与原归并统计保持不变；未 push。旧批次不可变证据仍保留。后台保持 PAUSED，未恢复合库。

## 后续验收基线

每个后续内容批次也必须登记为新的 transaction：冻结显式父validation、计划与写集，串行编译，保存原类型/数据运输、逐来源恢复和独立审查，再追加 owner-revisions。仅最新事务对照当前树，旧事务从后继的base提交读取历史源码；已接受的合同、日志和registry前缀不改写。`check_batch.py`及architecture-001专用编译脚本仅用于历史记录，不用于新的当前基线。新事务使用 `compile_transaction.py` 和 `record_transaction.py`，不得覆盖已接受runtime前缀。

本次恢复检查点：实现7245e76；architecture-002 running checkpoint与Indicator报告已保存。8source合同已批准，完整回归/最终事务验收仍在进行；权威merged447不提前增加。后台ACTIVE，77%已用。

有限维凸函数与Indicator完整验收检查点：455/815；385结论→249接口，131新主定理+116既有定理+2定义，另10helper。下一Constrained_Problem基础18项，57原合同已在固定4.13实际导出。公共旧接口保持，原strict-local名称与实际不等式方向差异已记录，不静默纠正。

约束基础18来源验收检查点：累计473来源，389结论→253接口。14数据保真、3数学canonical复用、1逻辑展开，未新建公共模块。下一752–757局部正则性六项；748–751需保留旧序列正切锥并证到现代cone的单向包含，不能同名静默替换。历史smoke增量少计1已在CONSTRAINED报告注明，冻结证据不改写。

局部正则性与旧正切锥十来源验收检查点：累计483来源，399结论→259接口。旧4.13序列定义保留并证forward subset现代cone，原Complete/globalDifferentiable保持；0新公共。下一758/759/760及761/762/764/765/766，优先无Complete的inactive和纯线性代数canonical，763kernel基留后。当前97/95、自然刷新后40/38限额是最新人类授权，不能用重置卡。

inactive与矩阵基础八来源验收检查点：累计491/815，407结论→263主接口，公共新增0。下一770/771/772/776/777/778/781–784的就绪辅助与仿射约束；未提前接受。当前97/95、自然刷新40/38政策不变，绝不用重置卡。

额度阶段转换：两次get_usage_limits确认reset标识1793293773和used0%，旧窗口最后83%，available resetcard仍1，助手未调用任何reset。已切换新窗口及未来自然刷新窗口40%上限、38%停止新证明；初始97/95只属于已结束的授权窗口。

给定CQ必要条件/KKT等九来源v2验收检查点：累计500/815，416结论→265主接口；公共新增0。依赖图v1审查漏边已记录，v2重新冻结/编译/独立批准。下一763/767/768/769，完整保留770/772/773等待办。新窗口40/38政策已生效，初始97/95窗口已结束；绝不用重置卡。

正则映射四来源验收：504/815、420→268；13fulltype/axiom与3边界使用例、852记录通过。下一770/772来源资源统计通道及773/774/775/780/785/786；不冒计私有辅助为公共合并。新窗口40/38已生效，禁止主动reset/carduse。

来源序列资源三项v2验收：507/815，423恢复=420→268公共映射+3具名来源资源，不计公共压缩。v1public-header阻断及修复记录保留。下一785/786公共射线/旧序列CQ/KKT草案已编译，尚未验收；先读runtime/constrained-affine-preparation/。新窗口40/38，禁止任何主动reset/card。

约束全57来源验收：architecture-009v2，512/815，428=425→273公共映射+3来源资源。唯一公共ray追加现有FeasibleSet；LICQ经IFT四接口，KKT共用mixedFarkas，2→4如实计拆分。全旧恢复/smoke/Books/轨道重验，554旧类型115数据体保持。下一Weak_Duality24项，草案与原合同在runtime/weak-duality-preparation；仍40/38，不主动reset/card/purchase，不push。

Weak_Duality24来源验收：architecture-010v2，536/815，447=444→289公共映射+3来源资源；5原数据保真，2对偶值接口和1有限凹和追加已有模块，全来源/旧smokes/Books/轨道通过。下一ADMM首16草案和原226合同在runtime/admm-foundation-preparation与admm-original-preparation；首批不新建公共模块。仍40/38，不主动reset/card/purchase，不push。

ADMM基础/块calculus35项v4验收：571/815，471=463→297公共映射+8具名来源资源，0新public；11数据保真。v3schema拒绝完整保留，v4单文件view逐对象绑定原226export，guard不变、3新nodes重新实编，strict11链/6组检查通过。下一44–65通用AL单块最优性与两块更新，runtime/admm-block-preparation草案仅预研。仍40/38，不主动reset/card/purchase，不push。

## 2026-10-23 最新人类推进要求

直接持续合库，不再每小步反复全量检查。先连续完成较大真实依赖批次，过程中只编译新增/改动模块、原结论恢复和直接消费者；批次完成后统一执行现有最终验收一次。旧记录保持原context，不伪称重跑。不修改验收器或放宽数学完整性。被自动审批拒绝的增量guard脚本没有执行；采用上述不改工具的安全替代。当前ADMM通用最优性18恢复已编译，能量/势函数核心在实现，正式验收仍571。
