# 次微分接口

按数学定义区分凸全局支撑、Fréchet局部支撑与limiting构造；空间维数及表示方式通过显式假设和证明桥接处理。`E`为实赋范空间，`E*`为连续对偶；内积向量表示另需指定实内积结构。

## 概念与假设

| 概念 | 函数值 | 基本表示／极限 | 空间条件 |
| --- | --- | --- | --- |
| 凸全局次微分 | EReal，实值为特化 | 代数对偶；连续对偶和内积向量为表示拉回 | 按表示引入所需结构，不默认有限维 |
| Fréchet局部次微分 | 实值；另有有限基点EReal版 | 连续对偶，局部ε支撑 | 实赋范空间；不需凸、完备或有限维 |
| strong limiting | 实值 | 连续对偶范数序列，保留函数值坐标 | 实赋范空间 |
| weak-star limiting | 实值 | 连续对偶弱星序列，保留函数值坐标 | 实赋范空间；不代替一般弱星闭包理论 |
| 向量limiting表示 | 实值 | 原内积向量范数序列 | 正向Riesz无需完备，逆向桥需CompleteSpace |

有限维是桥接定理的假设，不平行维护另一套定义；在该假设下，连续对偶的范数与弱星序列limiting相等。


## 凸分析

规范入口为 `ReasLib.Analysis.Convex.Subdifferential.All`。基础及表示分别位于 `Basic`、`ContinuousDual`、`InnerProduct`、`Within`。全局支撑以代数对偶和EReal为基础，连续对偶是其拉回；有限维时所有线性泛函连续。向量拉回不要求Complete，完整逆Riesz表示需要额外条件。

向量表示统一使用 `innerProduct...`，适用于一般实内积空间，不预设有限维。`Within`允许基点不属于集合；其空域情形是全支持空间。与指标函数比较时要明确基点属于集合。

## 非凸分析

规范入口为 `ReasLib.Analysis.Calculus.Subdifferential`。`Frechet.Defs`与`Frechet.Basic`采用连续对偶局部ε支持，不要求凸、内积或完备。`Frechet.Smooth`只使用局部估计和微分，不依赖ReasLib凸分析；`Frechet.Convex`单向引入凸理论以证明局部/全局支持等价。

`Limiting.InnerProduct.Basic`保留原向量norm序列定义：同时要求点收敛、函数值收敛、支持向量收敛。不完备空间也保留这一定义。它不被静默替换成对偶limiting的Riesz拉回，也不表示weak-star极限。

## 数学边界

现有凸EReal接口的effective_domain只排除⊤，允许⊥；finite_domain才同时排除±∞。不得通过无条件toReal转换扩展实值函数。有限基点扩展实值局部支持位于 `Frechet.EReal`；实值特化由 `frechetSubdifferential_coe` 精确桥接，±∞基点为空。

按规范数学模块导入；旧转发路径和重复别名已删除。`Subdifferential.Lipschitz` 直接拥有其两条定理。历史来源名与旧路径只保留在来源证据中。

## 检查

`test/Subdifferential.lean`提供泛型赋范/内积空间与旧新入口检查。完整来源证书和历史日志在完整Git工作树中保留；数学库不导入它们。固定Lean4.30.0及lake-manifest中的mathlib版本。


## 表示、拓扑与维数

新代码可使用 `innerProductSubdifferential`、`innerProductSubdifferentialAt`、`innerProductSubdifferentialWithinAt`、`innerProductFrechetSubdifferentialAt`、`innerProductLimitingSubdifferentialAt`。这五个名称分别拥有实际定义；重复别名和旧 `euclidean...` 名称已删除，本轮命名清理不新增数学结论。

本轮新增的strong/weak-star limiting仍用于实值函数 `f : E → ℝ`；扩展实值版本目前只提供Fréchet局部支持，尚未提供EReal limiting演算。

`Limiting.Basic` 的 `strongLimitingSubdifferentialAt` 使用连续对偶范数收敛；`Limiting.WeakStar` 的 `weakStarLimitingSubdifferentialAt` 明确使用弱星序列收敛。两者都要求点与函数值收敛。一般赋范空间中证明范数版本包含于弱星版本；`Limiting.FiniteDimensional` 在有限维假设下证明相等。这些构造不声称一般Banach空间中的序列极限等于任意弱星拓扑闭包，也不预设Asplund空间的次微分演算规则。

`Limiting.Representation` 证明向量范数limiting到连续对偶范数limiting的映射；反方向通过Riesz逆映射，需要CompleteSpace。`Limiting.Convex` 对实值凸函数将范数对偶limiting统一回 `subdifferentialAt`，不要求完备或有限维。图闭包使用三坐标 `(x,f x,p)`，不能删除函数值坐标。

按需求导入细模块；两个总入口提供全套接口，不意味着基础模块依赖有限维或凸理论。`test/SubdifferentialExtensions.lean` 包括一般赋范/不完备内积空间的接口检查、有限维特化及扩展实值单点指标函数边界。
