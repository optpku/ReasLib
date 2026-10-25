# 无约束最优性合并验收

本地实现提交 `b6b4dbff1c364e2bb819c20185a3a01e97a651e0`；唯一分支optlib-merge，无push。

全部5个原项已完成来源五gate与3单元验收：4个theorem归并为2个主接口（1新、1mathlib既有），另1个proof-indexed定义作为来源适配保留原参数与body，通过Iff.rfl展开验证，不公开平行谓词。

新接口 `ConvexOn.isMinOn_univ_iff_fderiv_eq_zero` 使用canonical fderiv，只要求函数凸且在指定点可微。正向复用一般局部Fermat，逆向复用点级导数下界。原式里的全局梯度连续和全局梯度场仅留在恢复证书；不能删去新iff中的点可微性，因为不可微时fderiv默认零。

累计已验收121原项：118条theorem/lemma、2个实例、1个定义。118条原结论对应77个主接口（62新、15既有），28组多对一涉及68个来源，减少40个重复入口；47组一对一、1组多对多，零新增公共helper。全局多对多仍单独报告，不直接算总体压缩率。

验证：287个core/root记录，121项恢复及额外定义体证书，44个使用例，201个不同声明完整类型/公理审计，3教材消费者通过。4个新使用例检验单点驻梯度、任意约束子集、无凸性局部Fermat和具体二次函数。无sorry/admit/新增axiom；仅允许propext/Classical.choice/Quot.sound。未运行lake build，未声明全Books或其余Optlib回归通过。

[技术验证](optimality-validation.json)、[来源独立审查](optimality-independent-contract-review.json)、[冻结方案](optimality-plan.json)、[原版完整类型](optimality-source-4.13-contracts.json)。原环境缺失缓存已按固定mathlib提交下载补齐；原checkout未修改。

下一前沿：LSmooth10项，复用既有is_l_smooth_on，分别抽象二次上界、一般映射cocoercivity与通用upper-model最小值gap界。
