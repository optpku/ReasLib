# Navier–Stokes 合并试点

入口是 [ns_merge.py](ns_merge.py)。在 ReasLib 的 `lean-4.35` 分支运行，默认读取相邻的 `ReasPool` 工作区以及其中已经编译的 NS 快照。可用 `--pool` 指定另一份来源工作区。两端共用 Lean 4.35.0 和锁定的 Mathlib。

## 持续迁入服务

已审查的候选提交可以交给 [队列分发器](ns_service.py)。用户级定时器在登录节点投递 Slurm 作业，
一个 AMD 作业依次验证局部调用方、全部 NS 与支撑模块、候选提交的主库整库。写入分支和逐文件清单后
生成发布回执。运行 `python3 -B scripts/ns_service.py status` 查看阶段及日志，
`python3 -B scripts/ns_service.py next` 列出依赖均已落盘的候选。
[队列安装、批次投递与恢复手册](../../work/NS-迁入服务.md)

## 全量有多大

2026-12-01 从两个 NS 源目录的 Lean import 头逐级追踪，得到 **844 个 NS 模块与 162 个外部支撑模块，共 1,006 个**。NS 源文件合计 104,320 行，连同支撑模块为 140,319 行。项目外的显式导入全部指向 Mathlib。依赖图有 58 层，第一层有 41 个模块。Lean 默认导入的基础环境由工具链提供。

| NS 源码分组 | 模块数 |
| --- | ---: |
| ForcedComputation | 576 |
| VelocityDetection | 152 |
| BalancedTransport | 60 |
| ShearFlows | 31 |
| Material | 21 |
| 两个 NS 目录的顶层文件 | 4 |

**首批选真实消费端 `VelocityDetection.MildScalar`。** 它直接使用反平方根积分模块。取其全部项目内前置，再加入三个已迁入的平稳方程模块，共 29 个来源模块。编译时保留 `MildScalar` 原文，让它通过原来的模块路径和声明名使用新库。四个已整理模块提供 51 个旧名，其中包括 `homogeneousDatum_zero` 和 `radiusSq_reflectZ` 两个带 `@[simp]` 的定理。

## 框架保留什么

1. **记录范围和顺序。** `plan.json` 按模块保存原名、目标名、源码 SHA-256、导入边、行数和最早可编译的层。每次选择一个下游模块时，自动包含其所有前置。完整模式也包含两个 NS 目录外的 162 个支撑模块。
2. **迁移实现。** 普通模块保留原声明、数学命名空间、证明和属性，仅调整本地 import 路径并补上来源。已整理的四个模块复用 ReasLib 实现，由兼容层保留旧名、两个 `abbrev` 和原有 `simp` 属性。遇到主库选项触发的具体编译错误，用 [逐文件补丁](ns_merge_patches) 修复并复编，原始 ReasPool 源码继续用于比对。专题中的重复证明可用同目录的 `.proofs` 文件重放。首行给出普通补丁应用后源码的 SHA-256 和新增导入。其余每行用制表符分开证明位置、原定理名及新证明项。位置采用“赋值符所在行:截至 `:=` 的字符数-证明结束行”，行号从 1 开始。源文件变更后需重新核对位置和命题。
3. **验证生产端和消费端。** 先在独立目录按主库实际 Lake 配置编译候选包，再构造通过 Lake 路径依赖引用该包的消费端，编译每个旧路径模块。`--all` 复制真实 ReasPool 根 Lake 配置及锁，在隔离目录运行原有的 `NavierStokes` 目标，并额外构建 162 个支撑模块的旧入口。批次覆盖 `MildScalar` 的前置时额外编译其原文。[Lean 审计](ns_merge_audit.lean) 把四个已整理模块的原始 `.olean` 与兼容入口中的同名声明逐项比较，核对类型、声明种类和定义体。普通搬迁模块的源码及改动可在原件、补丁和候选目录间直接比对。
4. **写入主库。** 两端成功后生成 `verified.json`。运行 `apply` 时重新核对来源、目标、依赖锁和已整理文件的摘要，已有同内容文件可复用，目标内容冲突会给出路径。它将本批受验模块写入当前分支并生成 `applied.json`。最终主库验收仍使用该分支实际工作树上的 `lake build ReasLib`。

该设计参考了 `formal:~/workspace/wlm/reaslib-unified-20261116/run/reviewed-execution-groups.json` 中的固定源码与前置分组，以及 `reaslib-scoped-batch-build` 的独立构建与回执。试点可由 Slurm 和两个 Lake 包直接运行。

## 运行和看结果

从 ReasPool 根目录提交，以下命令的日志按作业号区分。每次运行使用一个新回执目录。重试同一规模可沿用 `--build-cache` 指向的项目产物目录。并发批次各用自己的可写缓存。

```bash
cd /public/home/ias_zwwen/lcy/ReasPool
mkdir -p .lake/ns-integration
sbatch -p PWP_3080 -c 12 --mem=12G -t 00:20:00 -J ns-plan \
  -o .lake/ns-integration/plan-%j.log \
  --wrap='python3 -Bu ../reaslib-435/scripts/ns_merge.py plan --out .lake/ns-integration/plan-$SLURM_JOB_ID'
sbatch -p AMD -c 32 --mem=128G -t 02:00:00 -J ns-pilot \
  -o .lake/ns-integration/verify-%j.log \
  --wrap='python3 -Bu ../reaslib-435/scripts/ns_merge.py verify --build-cache .lake/ns-integration/cache-pilot --out .lake/ns-integration/pilot-$SLURM_JOB_ID'
```

在 `verify` 后加 `--module 原模块全名` 可验证单个数学结果及其依赖闭包，可重复给出多个模块。`--through-wave 2` 包含前两层共 112 个模块。`--all` 会为全部 1,006 个模块建立兼容入口。整批可从 AMD 64 核、320G 开始，用独立的 `cache-full`。查看进展时按日志中的实际 `Built ReasLib.Analysis.FluidMechanics.NavierStokes.…` 统计，Lake 总任务数还含 Mathlib 等依赖。

```bash
sbatch -p AMD -c 64 --mem=320G -t 04:00:00 -J ns-root \
  -o .lake/ns-integration/full-%j.log \
  --wrap='python3 -Bu ../reaslib-435/scripts/ns_merge.py verify --all --build-cache .lake/ns-integration/cache-full --out .lake/ns-integration/full-$SLURM_JOB_ID'
```

生成候选后，`status` 可以边编译边读取日志。它给出本批模块数、日志中已观察到成功的目标数、直接失败的模块，以及两端验证与落盘回执是否已生成。增量命中时 Lake 有时会静默复用产物，运行中的成功数是下界。

```bash
read -r -p '输入当前试点作业号 ' pilot_job
python3 -B ../reaslib-435/scripts/ns_merge.py status \
  --out ".lake/ns-integration/pilot-$pilot_job" --log ".lake/ns-integration/verify-$pilot_job.log"
```

```bash
read -r -p '输入已验证的试点作业号 ' pilot_job
python3 -B ../reaslib-435/scripts/ns_merge.py apply \
  --out ".lake/ns-integration/pilot-$pilot_job"
```

## 怎样判定完全合并

按三个里程碑记录进度。第一步是主库中的首批模块、旧路径与真实调用方均通过；第二步是全部 1,006 个目标与相应兼容模块通过，形成可审查的源码和声明对应表；第三步是把受验的生产端收进主库，给真实 ReasPool 配置可取得的 ReasLib 固定提交，用受验兼容文件替换对应旧实现，复验真实主库和原 844 模块目标。第三步还应对原目录外已迁入的支撑模块复验其余直接调用方。

运行目录下的 `provider/` 和 `consumer/` 是两端候选源码。`consumer/` 同时含测试文件，回接真实仓库时只取映射清单中对应旧模块路径的封装。独立消费端验证、主库落盘及真实下游切换各有自己的回执。一次全量候选编译通过，表示第二步达到；项目的数学定理和主题压缩率另外衡量。

截至 2026-12-01，29 模块批次通过作业 `466372` 并落盘，其实际主库全目标通过作业 `466404`。全量作业 `466569` 已通过两个 Lake 包、1,006 个模块与旧入口，以及原样客户端和 51 项旧声明审计。两次主验证均以 Slurm `COMPLETED 0:0` 结束。下游固定提交以及其余 977 个候选的主库落盘属于第三步。

## 按数学内容选择落点

`scripts/ns_alignment.py` 读取已编译的 Lean 模块。基线取试点迁入前的 ReasLib 提交，来源取全量演练的模块清单。应在与基线源文件一致、另有本次新增文件的已编译主库运行。已有目标文件的存在仅用于计算迁入成本，验收仍以构建回执为准。

在 ReasPool 根目录提交以下两个作业。第二步需要含 NumPy、SciPy 和 NetworkX 的 Python 环境。本集群的 `MS4L2O` 环境已装齐。

```bash
plan=.lake/ns-integration/full-466569/plan.json
runs=.lake/ns-alignment
mkdir -p "$runs"
extract=$(sbatch --parsable -p AMD -c 32 --mem=160G -t 01:00:00 \
  -o "$runs/index-%j.log" \
  --wrap="python3 -Bu ../reaslib-435/scripts/ns_alignment.py extract --plan $plan --out $runs/run-\$SLURM_JOB_ID")
sbatch -p AMD -c 16 --mem=80G -t 00:45:00 --dependency="afterok:$extract" \
  -o "$runs/rank-%j.log" \
  --wrap="OPENBLAS_NUM_THREADS=1 ~/.conda/envs/MS4L2O/bin/python -Bu ../reaslib-435/scripts/ns_alignment.py rank --plan $plan --out $runs/run-$extract"
```

结果在 `run-<编号>/alignment.json`。查 `exact` 取规范化类型相同的声明对，查 `similar` 取最多三个主库候选。按 `groups` 找经常互相导入的模块，按 `next_reviews` 在同一类中优先审查估计可节省证明行数多、直接使用方多、附带新增依赖少的文件。关系涉及定义、实例、参数特化或假设强弱时，需要另外写 Lean 验证。人工确认后，保留两个旧名字及其参数接口，先验证直接使用方，再验证原目标和主库。

需要验证能否直接引用已有定理时，生成四列 TSV，依次填原声明的绝对 `.olean` 路径、原声明全名、提供方模块名、提供方声明全名。在与实际包一致的 `LEAN_PATH` 下运行 `lean --run scripts/ns_alignment.lean prove input.tsv result.tsv`。每行都新建环境，把提供方常量作为原类型的证明交给内核。

首轮 NS 实验索引了主库 30,557 个模块和来源 1,006 个模块。在调参用的 400 个主库模块上选出数学符号权重 0.75，名称词项权重 0.25。另外 400 个模块按定理对半拆开测试，369 个找回原文件为第一名，391 个进入前五。构建产物中有自动生成的同名引理，`different_name_counts` 将这类匹配另计。异名精确匹配得到 25 对来源到主库、100 对来源内部关系。前者利用编译器产生的 `.ilean` 声明位置估计可省 138 行证明，未扣新增导入。后者的 `placement` 标注已有上游方向或需审查的共同依赖。Louvain 聚类只用于组队审查，有向 import 决定能否直接引用。主库外的定理蕴含关系需用具体证明建立。

首个基于比对结果的补丁在 `BalancedTransport.EffectiveArithmetic` 复用 `ReasLib.Computability.Primrec.Int` 的五个定理。局部回归可在上文的 `verify` 作业中指定两个 `--module`，分别选 `ReasPool.openai.OAI.MathematicalPhysics.NavierStokes.BalancedTransport.RelativeForce` 和同级的 `RationalAlgorithms`。它们会带入被修改的算术模块；作业 466945 已通过整个 13 模块闭包。受验候选中沿这些导入使用的主库源码摘要记录在 `verified.json` 的 `curated` 字段，落盘时重新核对。

## 从多个证明抽一个公共结果

从定理内部调用的 Mathlib 原理出发，也可以找到定理类型各异的使用方。在 ReasPool 根目录执行下面的 Slurm 提交。报告 `references.json` 的 `declaration` 和 `line` 来自 Lean 的 `.ilean` 引用位置。有些引用可能发生在陈述或类型中，需要查看对应源码。

```bash
mkdir -p .lake/ns-organic
sbatch -p AMD -c 16 --mem=48G -t 00:15:00 -o .lake/ns-organic/uses-%j.log \
  --wrap='python3 -Bu ../reaslib-435/scripts/ns_alignment.py uses --anchor summable_pow_mul_geometric_of_norm_lt_one --plan .lake/ns-integration/full-466569/plan.json --out .lake/ns-organic/uses-$SLURM_JOB_ID'
```

该原理在 1,006 个来源模块中定位到三个声明，其中一个是交替流的模型估计，几何级数只出现在证明中。对照这三处推导，可以把多项式乘几何级数的可求和性放入主库的 `ReasLib.Analysis.SpecificLimits.GeometricSeries`。再由位移幂的推论分别实例化，模型特有的尺度假设和系数比较留在原专题。后续可用相同命令检查其他 Mathlib 或 ReasLib 声明。`--anchor` 可重复指定。

## 迁入进度和旧入口回归

逐文件进度见 [NS 迁移清单](../../work/NS-迁移清单.md)。清单分别统计 NS 本体和被其导入的支撑模块。已迁入条目按分支提交中的入口和受验源文件摘要核对，直接链接到数学实现；仅在隔离环境编译通过的候选仍列为未迁入。

为一个已选择的闭包添加原样调用方，可以在 `verify` 后重复指定 `--client`。这些文件只在消费端编译，批次的落盘回执只包含 `--module` 选定的生产端闭包。例如选 `ForcedComputation.Scalar.WeaklySingularIntegral` 时，可把同目录的 `WeaklySingularContinuity` 与 `WeaklySingularOperator` 都作为调用方，三个参数均填写以 `ReasPool.openai.OAI.MathematicalPhysics.NavierStokes.` 开头的完整模块名。前者检验定义的一步展开，后者检验原定理能否在使用旧名称的代数证明中重写。
