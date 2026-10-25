# ADMM 来源合同的语义边界

固定来源 optsuite/optlib@5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3，当前只在本地 optlib-merge 整合，不改变原数学规格。

- OPTLIB-0100 的 nonempty 要求可行点同时是整个乘积空间的全局极小点。规范化为可行集与 unconstrained_problem_solutions 的交非空，未替换成 constrained_problem_solutions 非空。
- OPTLIB-0101 的 Admm_sub_Isunique 实际是 ∃ y, IsMinOn f univ y → x=y。取 y=x 即成立，不表示通常的唯一极小点。原定义与证明索引保留在来源层；OrbitData 仅删去两项恒真证明并由双向 Equiv 完整恢复，不给公共更新关系添加真正唯一性。
- OPTLIB-0102 的公共 augmentedLagrangian 用一般目标、残差和连续对偶乘子；无需原有限维/内积/凸性，且允许任意实数罚系数。旧三元组右结合与 Riesz 配对保持原表达式。
- OPTLIB-0103 的父问题、五项轨道数据、rho/tau范围和顺序完整保留：第一块使用旧第二块，第二块使用新第一块，乘子用两个新块。
- OPTLIB-0104 的三个 KKT 条件通过负伴随与连续对偶复合等式对应既有次梯度与可行性条件，未新造公共算法或KKT class。

两个已编译的数学边界例位于 ADMMSchemeSmoke.lean：常零函数的该谓词成立但极小点不唯一；平方和在线 x1+x2=1 上存在约束极小点，却没有可行的全域极小点。它们用于阻止无声加强/替换源合同，不是对源库的语义修正。

验收证据见 batches/scheme-validation.json；独立合同通过后才在总表标 merged。公共定理计数不增加，本批新增1公共定义，来源adapter定义与class另列。

后续 BCD/Scheme 与本文件同名，导出必须使用 check_source_file.py 的 --label BCDScheme 和独立 --snapshot，不能覆盖当前 Scheme.source.lean.txt 或 runtime/source-4.13/Scheme 证据。
