# Optlib 定理归并与合库效果

> 全部815项已有编译恢复；新增244项、11个公共定理待最终验收，当前权威统计仍571/815。



> 此表由账本、入库单元和人工记录的归并说明共同生成。数量反映接口整理，数学内容是否保持以合同与恢复证据为准。

原库固定提交 `5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3`：266 条 theorem + 429 条 lemma = **695 条原始结论候选**；连同定义等共 815 项。
这是完整源码的词法清点；已处理的来源文件已有固定原版 Lean 无省略完整类型导出，不能据此宣称全库已完成语义核定。

## 已实现范围：原来多少条，最终接口多少条

| 批次 | 原 theorem/lemma | 新增公共定理 | 首次复用既有公共接口 | 跨批次复用接口 | 多对一组数 | 参与归并的原定理 | 多对一减少入口 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| CALC-ADD | 32 | 32 | 0 | 0 | 0 | 0 | 0 |
| CALC-SMUL | 20 | 10 | 0 | 0 | 10 | 20 | 10 |
| CALC-BRIDGES | 3 | 0 | 2 | 0 | 0 | 0 | 0 |
| CALC-MUL | 6 | 3 | 1 | 0 | 2 | 4 | 2 |
| CALC-COMP | 6 | 5 | 0 | 0 | 1 | 2 | 1 |
| LMM-SEMICONTINUITY | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| LMM-CONTINUITY | 6 | 1 | 2 | 0 | 2 | 5 | 3 |
| LMM-FDERIV | 5 | 1 | 1 | 0 | 1 | 4 | 3 |
| LMM-GRADIENT-ESTIMATES | 4 | 1 | 0 | 0 | 1 | 4 | 3 |
| LMM-QUADRATIC | 5 | 1 | 1 | 1 | 1 | 3 | 2 |
| LMM-GRADIENT-CONTINUITY | 2 | 1 | 0 | 0 | 1 | 2 | 1 |
| LMM-MEANVALUE | 3 | 1 | 0 | 0 | 1 | 3 | 2 |
| LMM-PROD-NORMS | 5 | 0 | 5 | 0 | 0 | 0 | 0 |
| CVX-AFFINE | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| CVX-SUPPORT | 2 | 1 | 0 | 0 | 1 | 2 | 1 |
| CVX-FIRST-ORDER | 4 | 2 | 0 | 0 | 2 | 4 | 2 |
| CVX-MONOTONE | 6 | 1 | 0 | 0 | 1 | 6 | 5 |
| CVX-STRICT | 3 | 1 | 0 | 0 | 1 | 3 | 2 |
| OPT-FERMAT | 2 | 0 | 1 | 0 | 1 | 2 | 1 |
| OPT-CONVEX-STATIONARY | 2 | 1 | 0 | 0 | 1 | 2 | 1 |
| SMOOTH-DERIV-UPPER | 2 | 1 | 0 | 0 | 1 | 2 | 1 |
| SMOOTH-MAP-COCOERCIVE | 1 | 1 | 0 | 0 | 0 | 0 | 0 |
| SMOOTH-UPPER-MODEL-GAP | 1 | 1 | 0 | 0 | 0 | 0 | 0 |
| SMOOTH-QUADRATIC-MODEL | 1 | 1 | 0 | 0 | 0 | 0 | 0 |
| SMOOTH-COCOERCIVITY | 5 | 2 | 0 | 0 | 0 | 0 | 0 |
| SEQ-AVERAGE | 3 | 0 | 1 | 0 | 1 | 3 | 2 |
| CONVEX-FIRST-ORDER | 1 | 0 | 0 | 1 | 0 | 0 | 0 |
| GD-DESCENT | 1 | 1 | 0 | 0 | 0 | 0 | 0 |
| GD-POTENTIAL | 1 | 1 | 0 | 0 | 0 | 0 | 0 |
| GD-RATE | 1 | 1 | 0 | 0 | 0 | 0 | 0 |
| SC-DEFINITION | 2 | 0 | 1 | 0 | 1 | 2 | 1 |
| SC-UNIQUE | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| SC-CENTERED | 1 | 1 | 0 | 0 | 0 | 0 | 0 |
| SC-MONOTONE | 3 | 1 | 0 | 0 | 1 | 3 | 2 |
| SC-FIRST-ORDER | 1 | 1 | 0 | 0 | 0 | 0 | 0 |
| GDS-PAIR | 1 | 1 | 0 | 0 | 0 | 0 | 0 |
| GDS-FERMAT | 1 | 0 | 0 | 1 | 0 | 0 | 0 |
| GDS-RATE | 1 | 2 | 0 | 0 | 0 | 0 | 0 |
| BANACH-EPI-INTERIOR | 1 | 1 | 0 | 0 | 0 | 0 | 0 |
| BANACH-EPI-FRONTIER | 1 | 1 | 0 | 0 | 0 | 0 | 0 |
| BANACH-EPI-OPEN | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| BANACH-EXISTENCE | 1 | 3 | 0 | 0 | 0 | 0 | 0 |
| SG-DEFINITION-MEM | 2 | 0 | 1 | 0 | 1 | 2 | 1 |
| SG-VECTOR-UNIV | 2 | 1 | 0 | 0 | 1 | 2 | 1 |
| SG-RESTRICT | 1 | 1 | 0 | 0 | 0 | 0 | 0 |
| SG-GLOBAL-RIESZ | 2 | 0 | 1 | 0 | 1 | 2 | 1 |
| SG-WITHIN-RIESZ | 2 | 1 | 0 | 0 | 1 | 2 | 1 |
| SG-ZERO-MIN | 7 | 1 | 0 | 0 | 1 | 7 | 6 |
| SG-CONGR | 4 | 1 | 0 | 0 | 1 | 4 | 3 |
| SG-CLOSED-GLOBAL | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| SG-CLOSED-WITHIN | 1 | 1 | 0 | 0 | 0 | 0 | 0 |
| SG-CONVEX-GLOBAL | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| SG-CONVEX-WITHIN | 1 | 1 | 0 | 0 | 0 | 0 | 0 |
| SG-MONOTONE | 1 | 1 | 0 | 0 | 0 | 0 | 0 |
| SG-NONEMPTY | 2 | 1 | 0 | 0 | 1 | 2 | 1 |
| SG-SINGLETON | 3 | 1 | 0 | 0 | 1 | 3 | 2 |
| SG-POS-SCALAR | 2 | 1 | 0 | 0 | 1 | 2 | 1 |
| SG-ADD-SUBSET | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| SG-PRIVATE-LIMIT | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| SG-SUM-RULE | 1 | 2 | 0 | 0 | 0 | 0 | 0 |
| SG-NORM-ZERO | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| SG-ABS | 1 | 1 | 0 | 0 | 0 | 0 | 0 |
| MINIMA-COMPACT-SUBLEVEL | 2 | 1 | 0 | 0 | 1 | 2 | 1 |
| PROX-UNIQUE | 1 | 1 | 0 | 1 | 0 | 0 | 0 |
| PROX-QUADRATIC-CONVEX | 1 | 0 | 2 | 0 | 0 | 0 | 0 |
| PROX-SUBGRADIENT-UNIV | 1 | 0 | 0 | 1 | 0 | 0 | 0 |
| PROX-SCALING-TRANSLATION | 2 | 0 | 1 | 0 | 1 | 2 | 1 |
| PROX-QUADRATIC-PERTURBATION | 2 | 0 | 1 | 0 | 1 | 2 | 1 |
| PROX-BOUNDED-EXISTENCE | 2 | 1 | 0 | 0 | 1 | 2 | 1 |
| PROX-CONVEX-EXISTENCE | 2 | 0 | 1 | 0 | 1 | 2 | 1 |
| PROX-DUAL-KKT | 2 | 1 | 0 | 0 | 1 | 2 | 1 |
| PROX-DERIVATIVE-KKT | 2 | 1 | 0 | 0 | 1 | 2 | 1 |
| MINIMA-PRIVATE-INF | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| MINIMA-STRICT-QUASI-UNIQUE | 1 | 1 | 0 | 0 | 0 | 0 | 0 |
| PG-RATE | 1 | 2 | 0 | 0 | 0 | 0 | 0 |
| NS-POTENTIAL | 1 | 1 | 0 | 0 | 0 | 0 | 0 |
| NS-RATE | 1 | 1 | 0 | 0 | 0 | 0 | 0 |
| NAF-RATE | 2 | 3 | 0 | 0 | 1 | 2 | 1 |
| NAS-RATE | 2 | 2 | 0 | 0 | 1 | 2 | 1 |
| INV-KERNEL | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| INV-ADJOINT-KERNEL | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| INV-ADJOINT-INJECTIVE | 2 | 0 | 1 | 0 | 1 | 2 | 1 |
| INV-ADJOINT-SURJECTIVE | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| INV-LOWER-BOUND | 2 | 0 | 1 | 0 | 1 | 2 | 1 |
| INV-ADJOINT-BOUND | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| LASSO-DOT-MUL | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| LASSO-MUL-SUB | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| LASSO-INNER-DOT | 2 | 0 | 1 | 0 | 1 | 2 | 1 |
| LASSO-SIGN | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| LASSO-GRAM-ZERO | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| LASSO-QUADRATIC-GRADIENT | 2 | 1 | 0 | 0 | 1 | 2 | 1 |
| LASSO-LINEAR-GRADIENT | 1 | 0 | 0 | 1 | 0 | 0 | 0 |
| LASSO-QUADRATIC-CONVEX | 1 | 0 | 0 | 1 | 0 | 0 | 0 |
| LASSO-L1-CONVEX | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| LASSO-COORDINATE-PROX | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| LASSO-RATE | 1 | 0 | 0 | 1 | 0 | 0 | 0 |
| SGM-LIPSCHITZ | 3 | 1 | 1 | 0 | 0 | 0 | 0 |
| SGM-FINITE | 3 | 2 | 0 | 0 | 1 | 3 | 2 |
| SGM-CONVERGENCE | 1 | 1 | 0 | 0 | 0 | 0 | 0 |
| CONIC-CARATHEODORY | 2 | 1 | 0 | 0 | 1 | 2 | 1 |
| CLOSED-BRIDGE | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| CLOSED-MONOTONE | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| CLOSED-DECOMPOSITION | 1 | 0 | 0 | 1 | 0 | 0 | 0 |
| CLOSED-FINITE | 2 | 1 | 0 | 0 | 1 | 2 | 1 |
| FARKAS-COEFF-BRIDGE | 1 | 0 | 0 | 1 | 0 | 0 | 0 |
| FARKAS-SCALAR-BOUND | 2 | 0 | 1 | 0 | 1 | 2 | 1 |
| FARKAS-POSNEG | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| FARKAS-REINDEX | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| FARKAS-IRREFLEXIVE | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| FARKAS-MAX | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| FARKAS-MEMIMAGE | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| FARKAS-DISJOINT | 3 | 0 | 1 | 0 | 1 | 3 | 2 |
| FARKAS-MIXED-REPRESENTATION | 3 | 0 | 1 | 0 | 1 | 3 | 2 |
| FARKAS-MIXED-CLOSED | 1 | 0 | 0 | 1 | 0 | 0 | 0 |
| FARKAS-CONTINUOUS-DUAL | 1 | 1 | 0 | 0 | 0 | 0 | 0 |
| IMAGE-TAIL-SETS | 5 | 0 | 4 | 0 | 1 | 2 | 1 |
| IMAGE-TAIL-BOUNDS | 4 | 0 | 3 | 0 | 1 | 2 | 1 |
| IMAGE-TAIL-INF-MONOTONE | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| IMAGE-TAIL-INF-CONVERGENCE | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| IMAGE-CHOSEN-LIMIT-VIEWS | 3 | 0 | 2 | 1 | 0 | 0 | 0 |
| IMAGE-SUPPORT-INEQUALITIES | 2 | 0 | 1 | 0 | 1 | 2 | 1 |
| IMAGE-PAIRING-LIMIT | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| IMAGE-AFFINE-LIMIT | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| IMAGE-TRAJECTORY-BOUNDS | 2 | 0 | 1 | 1 | 0 | 0 | 0 |
| IMAGE-CONTINUOUS-DUAL-CLOSED-GRAPH | 2 | 1 | 0 | 0 | 1 | 2 | 1 |
| IMAGE-TAIL-INF-MEM | 2 | 0 | 1 | 0 | 1 | 2 | 1 |
| IMAGE-DOMINATED-TAIL-INF | 1 | 0 | 0 | 1 | 0 | 0 | 0 |
| IMAGE-TAIL-FAMILY-MONOTONE | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| IMAGE-CANONICAL-LIMINF-MONOTONE | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| IMAGE-SUM-RANGE-BOUNDS | 2 | 0 | 2 | 0 | 0 | 0 | 0 |
| IMAGE-SUM-DATA-PROJECTION | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| IMAGE-SUM-TAIL-INF-BOUND | 2 | 0 | 1 | 0 | 1 | 2 | 1 |
| IMAGE-SUM-TAIL-LIMIT | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| IMAGE-CANONICAL-LIMINF-ADD | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| IMAGE-RECIPROCAL-POSITIVE | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| IMAGE-TAIL-INF-EVENTUAL-INTERVAL | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| IMAGE-NEAR-INFIMUM-POINT | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| IMAGE-RECIPROCAL-LIMIT | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| IMAGE-RECIPROCAL-ENDPOINT-LIMITS | 2 | 0 | 1 | 1 | 0 | 0 | 0 |
| IMAGE-SHIFTED-SQUEEZE | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| IMAGE-CHOICE-STEP-WITNESS | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| IMAGE-CHOICE-INTERVAL-SPEC | 1 | 0 | 0 | 1 | 0 | 0 | 0 |
| IMAGE-CHOICE-STRICT-MONOTONE | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| IMAGE-CANONICAL-LIMINF-SUBSEQUENCE | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| IMAGE-EVENTUAL-PULLBACK | 2 | 0 | 1 | 0 | 1 | 2 | 1 |
| IMAGE-LSC-LOWER-BOUNDED | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| IMAGE-COMPOSITION-DATA-PROJECTION | 1 | 0 | 0 | 1 | 0 | 0 | 0 |
| IMAGE-COMPOSITION-SUBSEQ-EVENTUAL | 1 | 0 | 0 | 1 | 0 | 0 | 0 |
| IMAGE-LSC-CANONICAL-LIMINF | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| IMAGE-CONVERGENT-RANGE-BOUNDS | 2 | 0 | 1 | 1 | 0 | 0 | 0 |
| IMAGE-CONVERGENT-LIMINF | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| IMAGE-CONSTANT-SEQUENCE-LIMIT | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| IMAGE-CONSTANT-LIMINF | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| IMAGE-TRACE-DATA-PROJECTIONS | 2 | 0 | 0 | 1 | 1 | 2 | 1 |
| IMAGE-OBJECTIVE-TRACE-UPPER | 1 | 0 | 0 | 1 | 0 | 0 | 0 |
| IMAGE-PAIRING-TRACE-UPPER | 1 | 0 | 0 | 1 | 0 | 0 | 0 |
| IMAGE-SUPPORT-SUM-LIMINF-UPPER | 2 | 0 | 0 | 1 | 1 | 2 | 1 |
| IMAGE-OBJECTIVE-TRACE-LIMINF | 1 | 0 | 0 | 1 | 0 | 0 | 0 |
| IMAGE-PAIRING-TRACE-LIMINF | 2 | 0 | 0 | 1 | 1 | 2 | 1 |
| IMAGE-TRACE-LIMIT-SUM-LOWER | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| IMAGE-CANONICAL-TRACE-SUM-LOWER | 2 | 0 | 0 | 1 | 1 | 2 | 1 |
| QUASICONVEX-SUBLEVEL-TANGENT | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| GRAD-DIV-ABS | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| GRAD-DIV-NORM | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| GRAD-DIV-RECIPROCAL-ORDER | 2 | 0 | 1 | 0 | 1 | 2 | 1 |
| GRAD-DIV-CANCELLATION | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| GRAD-DIV-INVERSE-CHAIN | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| FRECHET-LIMINF-EPSILON-BRIDGE | 1 | 1 | 0 | 0 | 0 | 0 | 0 |
| FRECHET-ADDITION | 1 | 1 | 0 | 0 | 0 | 0 | 0 |
| FRECHET-NONNEGATIVE-SCALING | 1 | 1 | 0 | 0 | 0 | 0 | 0 |
| FRECHET-LOCAL-MINIMUM | 1 | 1 | 0 | 0 | 0 | 0 | 0 |
| VECTOR-LIMITING-CONSTANT-WITNESSES | 2 | 1 | 0 | 0 | 1 | 2 | 1 |
| FRECHET-CONVEX-BRIDGE | 1 | 1 | 0 | 0 | 0 | 0 | 0 |
| FRECHET-OPPOSITE-UNIQUENESS | 1 | 1 | 0 | 0 | 0 | 0 | 0 |
| FRECHET-DERIVATIVE-CHARACTERIZATION | 1 | 1 | 0 | 0 | 0 | 0 | 0 |
| FRECHET-DIFFERENTIABLE-SINGLETON | 1 | 1 | 0 | 0 | 0 | 0 | 0 |
| FRECHET-SMOOTH-SUM | 2 | 1 | 0 | 0 | 1 | 2 | 1 |
| VECTOR-LIMITING-SMOOTH-SINGLETON | 1 | 1 | 0 | 0 | 0 | 0 | 0 |
| VECTOR-LIMITING-SMOOTH-DECOMPOSITION | 1 | 1 | 0 | 0 | 0 | 0 | 0 |
| NONCONVEX-PROXIMAL-NECESSARY | 3 | 1 | 0 | 0 | 1 | 3 | 2 |
| KL-VALUE-GRAPH-CLOSURE | 1 | 1 | 0 | 0 | 0 | 0 | 0 |
| KL-VALUE-GRAPH-SEQUENTIAL | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| KL-LINEAR-DERIVATIVE | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| KL-ENNREAL-RECIPROCAL | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| KL-ENNREAL-PRODUCT-ORDER | 2 | 0 | 1 | 0 | 1 | 2 | 1 |
| KL-CONSTANT-VALUE | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| KL-DESINGULARIZER-POSITIVE | 1 | 1 | 0 | 0 | 0 | 0 | 0 |
| KL-DESINGULARIZER-LINEAR | 1 | 1 | 0 | 0 | 0 | 0 | 0 |
| KL-NONCRITICAL-SLOPE | 1 | 1 | 0 | 0 | 0 | 0 | 0 |
| KL-NONCRITICAL-POINT | 1 | 1 | 0 | 0 | 0 | 0 | 0 |
| KL-UNIFORMIZATION | 1 | 1 | 0 | 0 | 0 | 0 | 0 |
| L1-MAP-CONTINUITY | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| L1-BASIS-EVALUATION | 3 | 0 | 1 | 0 | 1 | 3 | 2 |
| L1-COORDINATE-COLLAPSE | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| L1-COORDINATE-DECOMPOSITION | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| L1-WEIGHTED-NORM | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| L1-BALL-POLYTOPE-RECOVERY | 1 | 1 | 0 | 0 | 0 | 0 | 0 |
| L1-WEIGHTED-MAP-INJECTIVE | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| CVX-BALL-BOUNDED | 1 | 1 | 0 | 0 | 0 | 0 | 0 |
| CVX-SHRUNK-BALL-LIPSCHITZ | 2 | 0 | 1 | 0 | 1 | 2 | 1 |
| CVX-LOCAL-UPPER-LIPSCHITZ | 2 | 0 | 1 | 0 | 1 | 2 | 1 |
| CVX-FINITE-CONTINUITY | 2 | 0 | 1 | 0 | 1 | 2 | 1 |
| CVX-FINITE-LOCAL-LIPSCHITZ | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| CNSTR-ACTIVE-SUBSET | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| CNSTR-AFFINE-EXPANSION | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| CNSTR-AFFINE-SYMMETRY | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| CNSTR-LINEARIZED-CONVEX | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| CNSTR-TANGENT-NECESSARY | 4 | 0 | 1 | 0 | 1 | 4 | 3 |
| CNSTR-C1-GRADIENT | 1 | 0 | 0 | 1 | 0 | 0 | 0 |
| CNSTR-C1-DIFFERENTIABLE | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| CNSTR-INACTIVE-POSITIVE | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| CNSTR-NEIGHBORHOOD-GRADIENT | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| CNSTR-FINITE-GRADIENT | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| CNSTR-STRICT-DERIVATIVE | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| CNSTR-INACTIVE-DIRECTION | 1 | 0 | 0 | 1 | 0 | 0 | 0 |
| CNSTR-FINITE-CLOSED-INTERVAL | 1 | 0 | 0 | 1 | 0 | 0 | 0 |
| CNSTR-ALL-INACTIVE-DIRECTION | 1 | 0 | 0 | 1 | 0 | 0 | 0 |
| CNSTR-LICQ-DIMENSION | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| CNSTR-LICQ-ROW-RANK | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| CNSTR-MATRIX-COORDINATES | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| CNSTR-SQUARE-KERNEL-RANK | 2 | 0 | 1 | 0 | 1 | 2 | 1 |
| CNSTR-INVERSE-NORM | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| CNSTR-GIVEN-CQ-DESCENT | 2 | 0 | 0 | 1 | 1 | 2 | 1 |
| CNSTR-SUBTYPE-SUM | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| CNSTR-AFFINE-REPRESENTATION | 2 | 0 | 0 | 1 | 1 | 2 | 1 |
| CNSTR-AFFINE-GRADIENT | 2 | 0 | 0 | 1 | 1 | 2 | 1 |
| CNSTR-GIVEN-CQ-KKT | 1 | 0 | 0 | 1 | 0 | 0 | 0 |
| CNSTR-KERNEL-BASIS | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| CNSTR-ORTHOGONAL-BLOCK | 1 | 0 | 0 | 1 | 0 | 0 | 0 |
| CNSTR-ROW-STRICT-DERIVATIVE | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| CNSTR-IMPLICIT-SEQUENCE | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| CNSTR-LICQ-CQ | 2 | 0 | 4 | 0 | 0 | 0 | 0 |
| CNSTR-LICQ-KKT | 1 | 0 | 0 | 1 | 0 | 0 | 0 |
| CNSTR-AFFINE-CQ | 1 | 1 | 0 | 0 | 0 | 0 | 0 |
| CNSTR-AFFINE-CQ-KKT | 1 | 0 | 0 | 1 | 0 | 0 | 0 |
| DUAL-EMPTY-VALUES | 3 | 0 | 2 | 0 | 1 | 2 | 1 |
| DUAL-ORDER-BOUNDS | 2 | 0 | 2 | 0 | 0 | 0 | 0 |
| DUAL-EXTREMUM-VALUES | 3 | 0 | 3 | 1 | 0 | 0 | 0 |
| DUAL-WEAK-VALUES | 3 | 1 | 0 | 0 | 1 | 3 | 2 |
| DUAL-CONCAVE-SUM | 1 | 1 | 0 | 0 | 0 | 0 | 0 |
| DUAL-CONVEX-LAGRANGIAN | 1 | 0 | 2 | 1 | 0 | 0 | 0 |
| DUAL-DIFFERENTIABLE-LAGRANGIAN | 1 | 0 | 3 | 0 | 0 | 0 | 0 |
| DUAL-COMPLEMENTARY-VALUE | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| DUAL-KKT-ATTAINMENT | 3 | 1 | 0 | 1 | 0 | 0 | 0 |
| DUAL-OPTIMAL-MULTIPLIERS | 1 | 0 | 0 | 2 | 0 | 0 | 0 |
| ADMM-CONVEX-CONTINUITY | 2 | 0 | 0 | 1 | 1 | 2 | 1 |
| ADMM-AFFINE-PAIRING-CONVEX | 2 | 0 | 2 | 0 | 0 | 0 | 0 |
| ADMM-AFFINE-QUADRATIC-CONVEX | 2 | 0 | 2 | 1 | 0 | 0 | 0 |
| ADMM-CONSTANT-GRADIENT | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| ADMM-AFFINE-PAIRING-GRADIENT | 3 | 0 | 1 | 2 | 0 | 0 | 0 |
| ADMM-PAIRING-CONTINUITY | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| ADMM-NORM-REVERSE | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| ADMM-AFFINE-QUADRATIC-GRADIENT | 2 | 0 | 0 | 1 | 1 | 2 | 1 |
| ADMM-SMOOTH-SUBGRADIENT | 3 | 0 | 0 | 1 | 1 | 3 | 2 |
| ADMM-FIRST-BLOCK-SUBGRADIENT | 2 | 0 | 0 | 2 | 0 | 0 | 0 |
| 合计（来源与目标各自去重） | **463** | **145** | **162** | 按目标去重 | **95** | **246** | **151** |

当前公共映射子集 **463 → 297**个主接口（新增主接口 135、复用既有 162）；另有10条公开helper，新增公共定理总数145；压缩率：**不直接计算（包含多对多、拆分或公共辅助定理）**。尚有 **224** 条原 theorem/lemma 未进入上述实现范围。
既有接口中包含160个定理、2个定义。多对一中2组为定义构造/消去复用；其余93组进入公共定理，减少149个定理入口，不能把定义复用冒充新定理。
一对一 170 组，一对多 1 组，多对多 11 组；新增公共辅助定理 10 条。
**最终验收：471 条来源结论，277 个完整目标组。** 验收状态按来源五项 gate 与所需子单元计算；实现范围与最终验收分别列示。

以上是覆盖子集，不能把 695 → 297 当作全库成果。471 个测试恢复 theorem 不计入 145 条新增公共 API。直接复用既有定理只计算足以承接原陈述的最终接口，证明中调用 mathlib 引理另作复用说明。

跨批次共用目标按全局连通组统计；批次组数不能相加作为全局总数。

## 归并与多对多复用的具体对应

| 原声明（稳定 ID 与原名） | 统一公共接口 | 原来 → 现在 | 归并依据 |
| --- | --- | ---: | --- |
| [OPTLIB-0003](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Inv_bounded.lean#L31) `KerA'A_bot`<br>[OPTLIB-0004](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Inv_bounded.lean#L36) `A'A_inj` | [`ContinuousLinearMap.adjoint_comp_self_injective_iff`](https://github.com/leanprover-community/mathlib4/blob/c5ea00351c28e24afc9f0f84379aa41082b1188f/Mathlib/Analysis/InnerProductSpace/Adjoint.lean) | 2 → 1 | Bothkerneltrivialityandinjectivity are equivalent views of the same adjoint-composition injectivity iff. |
| [OPTLIB-0006](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Inv_bounded.lean#L44) `inv_bounded₁`<br>[OPTLIB-0008](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Inv_bounded.lean#L64) `inv_bounded₂` | [`LinearMap.injective_iff_antilipschitz`](https://github.com/leanprover-community/mathlib4/blob/c5ea00351c28e24afc9f0f84379aa41082b1188f/Mathlib/Analysis/Normed/Module/FiniteDimension.lean) | 2 → 1 | Finite-domain injectivenormlowerbound is the same canonical Antilipschitz interface instantiated atA†A orA; no distinct inverse-boundowners needed. |
| [OPTLIB-0021](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L93) `f₁_continuous`<br>[OPTLIB-0022](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L96) `f₂_continuous`<br>[OPTLIB-0401](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/FiniteDimensionalConvexFunctionsLocallyLipschitz.lean#L314) `LocallyUpperBounded`<br>[OPTLIB-0404](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/FiniteDimensionalConvexFunctionsLocallyLipschitz.lean#L498) `FiniteDimensionalConvexFunctionsContinous` | [`ConvexOn.continuousOn`](https://github.com/leanprover-community/mathlib4/blob/c5ea00351c28e24afc9f0f84379aa41082b1188f/Mathlib/Analysis/Convex/Continuous.lean) | 4 → 1 | 现有共享接口在ADMM消费者中复用，逐来源target子集保持；4来源→1不同接口只是依赖图归并，不宣称所有完整陈述互相等价。直接复用有限维实凸函数在开域的连续性，保留原Setting与有限维参数；不依赖KKT命题证明。 |
| [OPTLIB-0023](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L99) `inner_convex1`<br>[OPTLIB-0024](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L133) `inner_convex2`<br>[OPTLIB-0025](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L168) `norm_covex1`<br>[OPTLIB-0026](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L201) `norm_covex2` | [`ConvexOn.comp_affineMap`](https://github.com/leanprover-community/mathlib4/blob/c5ea00351c28e24afc9f0f84379aa41082b1188f/Mathlib/Analysis/Convex/Function.lean)<br>[`ConvexOn.smul`](https://github.com/leanprover-community/mathlib4/blob/c5ea00351c28e24afc9f0f84379aa41082b1188f/Mathlib/Analysis/Convex/Function.lean)<br>[`LinearMap.convexOn`](https://github.com/leanprover-community/mathlib4/blob/c5ea00351c28e24afc9f0f84379aa41082b1188f/Mathlib/Analysis/Convex/Function.lean)<br>[`half_norm_sq_convexOn_univ`](../../ReasLib/Analysis/Normed/Convex.lean) | 4 → 4 | 现有共享接口在ADMM消费者中复用，逐来源target子集保持；4来源→4不同接口只是依赖图归并，不宣称所有完整陈述互相等价。线性泛函凸性与仿射预合成共同承接两块配对凸性；逐来源各用两接口，无新增包装。共享既有half平方范数凸性、仿射预合成、非负rho缩放；原rho>0保留。 |
| [OPTLIB-0028](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L241) `ADMM_iter_process₁'_eq3_1`<br>[OPTLIB-0033](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L297) `ADMM_iter_process₁'_eq3_2`<br>[OPTLIB-0037](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L413) `ADMM_iter_process₁'_eq3_3`<br>[OPTLIB-0040](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L441) `ADMM_iter_process₁'_eq2_1`<br>[OPTLIB-0043](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L469) `ADMM_iter_process₁'_eq1`<br>[OPTLIB-0517](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/Subgradient.lean#L279) `SubderivWithinAt_eq_gradient`<br>[OPTLIB-0518](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/Subgradient.lean#L360) `SubderivWithinAt_eq_FDeriv`<br>[OPTLIB-0519](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/Subgradient.lean#L369) `SubderivAt_eq_gradient`<br>[OPTLIB-0532](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/Subgradient.lean#L488) `SubderivAt.add` | [`subdifferentialAt_add_eq_of_continuousAt`](../../ReasLib/Analysis/Convex/ContinuousSubdifferentialSum.lean)<br>[`subdifferentialWithinAt_eq_singleton`](../../ReasLib/Analysis/Convex/SubdifferentialWithin/Singleton.lean) | 9 → 2 | 现有共享接口在ADMM消费者中复用，逐来源target子集保持；9来源→2不同接口只是依赖图归并，不宣称所有完整陈述互相等价。连续对偶sumrule和三个singleton计算共同恢复第一块的完整次梯度分解；43映射sum+singleton，不能仅记等式对称。此批尚不使用轨道更新。三具体单点集复用连续对偶凸可微singleton与已接受向量/Riesz桥。来源有限维实例提供完备性；公共核心不增加完备假设。 |
| [OPTLIB-0029](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L248) `inner_gradient`<br>[OPTLIB-0030](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L264) `ADMM_iter_process₁'_eq3_2'_1`<br>[OPTLIB-0311](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/LASSO.lean#L115) `linear_gradient`<br>[OPTLIB-0625](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Lemmas.lean#L323) `gradient_of_inner_const` | [`ContinuousLinearMap.adjoint_inner_left`](https://github.com/leanprover-community/mathlib4/blob/c5ea00351c28e24afc9f0f84379aa41082b1188f/Mathlib/Analysis/InnerProductSpace/Adjoint.lean)<br>[`ContinuousLinearMap.hasFDerivAt`](https://github.com/leanprover-community/mathlib4/blob/c5ea00351c28e24afc9f0f84379aa41082b1188f/Mathlib/Analysis/Calculus/FDeriv/Linear.lean) | 4 → 2 | 现有共享接口在ADMM消费者中复用，逐来源target子集保持；4来源→2不同接口只是依赖图归并，不宣称所有完整陈述互相等价。常向量内积的梯度与复合矩阵线性泛函梯度，都由ContinuousLinearMap.hasFDerivAt经Riesz及伴随运输恢复；复合A不需要新增独立微分核心，私有来源保持私有。通用线性配对梯度由CLM导数和adjoint配对组合；仿射常数平移复用已接受CALC-ADD。29无ADMM参数和有限维要求；原双Complete保留。 |
| [OPTLIB-0031](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L269) `ADMM_iter_process₁'_eq3_2'`<br>[OPTLIB-0555](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L156) `HasGradientAt.add_const`<br>[OPTLIB-0782](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Constrained_Problem.lean#L1306) `LinearCQ_linear_constraint_gradient_eq`<br>[OPTLIB-0784](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Constrained_Problem.lean#L1322) `LinearCQ_linear_constraint_gradient_ineq` | [`HasGradientAt.add_const`](../../ReasLib/Analysis/Calculus/Gradient/Add.lean) | 4 → 1 | 现有共享接口在ADMM消费者中复用，逐来源target子集保持；4来源→1不同接口只是依赖图归并，不宣称所有完整陈述互相等价。线性泛函导数通过已验收HasGradientAt.add_const给仿射梯度；与0555共享CALC-ADD owner，不新增公开包装。通用线性配对梯度由CLM导数和adjoint配对组合；仿射常数平移复用已接受CALC-ADD。29无ADMM参数和有限维要求；原双Complete保留。 |
| [OPTLIB-0035](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L312) `Gradient_of_quadratic_forms`<br>[OPTLIB-0036](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L373) `ADMM_iter_process₁'_eq3_3'`<br>[OPTLIB-0310](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/LASSO.lean#L61) `quadratic_gradient`<br>[OPTLIB-0312](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/LASSO.lean#L131) `affine_sq_gradient` | [`ContinuousLinearMap.hasGradientAt_const_mul_norm_sub_sq`](../../ReasLib/Analysis/Calculus/LeastSquares.lean) | 4 → 1 | 现有共享接口在ADMM消费者中复用，逐来源target子集保持；4来源→1不同接口只是依赖图归并，不宣称所有完整陈述互相等价。复用已接受leastSquares的零偏移与一般残差特化，保留原Complete和ADMM来源参数，不计已有公共定理再次新增。 |
| [OPTLIB-0293](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/GD/GradientDescent.lean#L32) `mono_sum_prop_primal`<br>[OPTLIB-0294](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/GD/GradientDescent.lean#L49) `mono_sum_prop_primal'`<br>[OPTLIB-0295](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/GD/GradientDescent.lean#L65) `mono_sum_prop` | [`Finset.card_nsmul_le_sum`](https://github.com/leanprover-community/mathlib4/blob/c5ea00351c28e24afc9f0f84379aa41082b1188f/Mathlib/Algebra/Order/BigOperators/Group/Finset.lean) | 3 → 1 | 三种末项/平均/平移索引统一复用 Finset.card_nsmul_le_sum，分别证明原式，不增加重复序列API。 |
| [OPTLIB-0299](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/GD/GradientDescent.lean#L124) `convex_function`<br>[OPTLIB-0366](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ConvexFunction.lean#L58) `Convex_first_order_condition`<br>[OPTLIB-0370](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ConvexFunction.lean#L219) `Convex_first_order_condition'` | [`ConvexOn.firstOrder_of_hasFDerivAt`](../../ReasLib/Analysis/Convex/FirstOrder.lean) | 3 → 1 | GD中凸函数一阶支撑与ConvexFunction的泛型/梯度版本共享点级Fréchet导数支撑接口；梯度配对及换号在来源恢复层处理，跨批只计一个公共目标。 |
| [OPTLIB-0304](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/GD/GradientDescentStronglyConvex.lean#L126) `lipschitz_derivxm_eq_zero`<br>[OPTLIB-0788](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/OptimalityConditionOfUnconstrainedProblem.lean#L27) `optimal_no_descent_direction`<br>[OPTLIB-0789](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/OptimalityConditionOfUnconstrainedProblem.lean#L99) `first_order_unconstrained` | [`IsLocalMin.hasFDerivAt_eq_zero`](https://github.com/leanprover-community/mathlib4/blob/c5ea00351c28e24afc9f0f84379aa41082b1188f/Mathlib/Analysis/Calculus/LocalExtr/Basic.lean) | 3 → 1 | 强凸GD的极小点梯度零与原无约束一阶条件均复用点级Fermat；原Lipschitz、正常数和梯度连续性在来源层保留，公共目标不需要。三来源各自恢复，跨批次仅计一次。 |
| [OPTLIB-0308](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/LASSO.lean#L48) `norm2eq_dot`<br>[OPTLIB-0309](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/LASSO.lean#L56) `real_inner_eq_dot` | [`EuclideanSpace.inner_eq_star_dotProduct`](https://github.com/leanprover-community/mathlib4/blob/c5ea00351c28e24afc9f0f84379aa41082b1188f/Mathlib/Analysis/InnerProductSpace/PiL2.lean) | 2 → 1 | 同一Euclidean内积表示的自配对与一般配对，共享inner_eq_star_dotProduct；norm-square经既有自内积公式恢复，无新公开包装。 |
| [OPTLIB-0313](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/LASSO.lean#L163) `affine_sq_convex`<br>[OPTLIB-0720](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/Proximal.lean#L360) `convex_of_norm_sq` | [`ConvexOn.pow`](https://github.com/leanprover-community/mathlib4/blob/c5ea00351c28e24afc9f0f84379aa41082b1188f/Mathlib/Analysis/Convex/Mul.lean)<br>[`convexOn_dist`](https://github.com/leanprover-community/mathlib4/blob/c5ea00351c28e24afc9f0f84379aa41082b1188f/Mathlib/Analysis/Normed/Module/Convex.lean) | 2 → 2 | LASSO仿射残差平方的凸性与原一般距离平方凸性共享convexOn_dist/ConvexOn.pow链；0313再作非负缩放及线性预合成。两来源两owner属多对多，不能算作两条结论压成一条。 |
| [OPTLIB-0320](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/LASSO.lean#L410) `LASSO_converge`<br>[OPTLIB-0335](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ProximalGradient.lean#L39) `proximal_gradient_method_converge` | [`is_l_smooth_on.proximal_gradient_rate`](../../ReasLib/Optimization/Algorithms/ProximalGradient/ProximalGradient.lean) | 2 → 1 | LASSO固定步长收敛率是一般proximal_gradient_rate的真实算法消费者：通过原Gram范数正常数、t=1/L和显式坐标更新得到PG轨道；不是复制一个LASSO专属公共率。两原完整结论分别恢复。 |
| [OPTLIB-0322](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/Nesterov/NesterovAccelerationFirst.lean#L41) `Nesterov_first_converge`<br>[OPTLIB-0325](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/Nesterov/NesterovAccelerationFirst.lean#L333) `Nesterov_first_fix_stepsize_converge` | [`is_l_smooth_on.accelerated_proximal_gradient_rate`](../../ReasLib/Optimization/Algorithms/ProximalGradient/AcceleratedProximalGradient.lean) | 2 → 1 | Fixed positive reciprocalstep andspecificweight schedule are a specialization ofthe samevariable-step trajectory rate; originalclass assumptions anddata recovered independently. |
| [OPTLIB-0327](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/Nesterov/NesterovAccelerationSecond.lean#L44) `Nesterov_second_convergence`<br>[OPTLIB-0330](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/Nesterov/NesterovAccelerationSecond.lean#L424) `Nesterov_second_fix_stepsize_converge` | [`is_l_smooth_on.averaged_proximal_gradient_rate`](../../ReasLib/Optimization/Algorithms/ProximalGradient/AveragedProximalGradient.lean) | 2 → 1 | Fixed reciprocalstep andpositive-indexweight schedule specialize the same auxiliaryprox trajectory rate; sourcezeroindex data retained. |
| [OPTLIB-0336](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/SubgradientMethod.lean#L34) `bounded_subgradient_to_Lipschitz`<br>[OPTLIB-0337](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/SubgradientMethod.lean#L81) `Lipschitz_to_bounded_subgradient`<br>[OPTLIB-0338](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/SubgradientMethod.lean#L121) `bounded_subgradient_iff_Lipschitz` | [`lipschitzWith_of_subdifferentialAt_norm_le`](../../ReasLib/Analysis/Convex/SubdifferentialLipschitz.lean)<br>[`strongDualSubdifferential_subset_closedBall_of_lipschitzOnWith_closure`](../../ReasLib/Analysis/Convex/SubdifferentialBounded.lean) | 3 → 2 | 原两个方向与iff同属一组；iff分解后重用前向一般支撑定理及既有反向closedBall界，三原合同分别恢复。 |
| [OPTLIB-0340](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/SubgradientMethod.lean#L149) `subgradient_method_converge`<br>[OPTLIB-0341](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/SubgradientMethod.lean#L235) `subgradient_method_fix_step_size`<br>[OPTLIB-0342](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/SubgradientMethod.lean#L260) `subgradient_method_fixed_distance` | [`subgradient_weighted_lower_bound`](../../ReasLib/Optimization/Algorithms/Subgradient/SubgradientMethod.lean) | 3 → 1 | 一般率、常步长与固定运动距离率共享精确范数误差势函数；代入顺序区别保留，旧三式各自恢复。 |
| [OPTLIB-0355](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ClosedCone.lean#L38) `cone_trans`<br>[OPTLIB-0381](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/Farkas.lean#L44) `polyhedra_iff_cone` | [`Submodule.mem_span_image_finset_iff_exists_fun`](https://github.com/leanprover-community/mathlib4/blob/c5ea00351c28e24afc9f0f84379aa41082b1188f/Mathlib/LinearAlgebra/Finsupp/LinearCombination.lean) | 2 → 1 | 两种有限子类型/全索引非负系数表示共享canonical有限span系数桥；source exactsum-image等式分别恢复。 |
| [OPTLIB-0357](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ClosedCone.lean#L71) `cone_eq_finite_union`<br>[OPTLIB-0363](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ConicCaratheodory.lean#L36) `mem_conic_erase`<br>[OPTLIB-0364](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ConicCaratheodory.lean#L103) `conic_Caratheodory` | [`PointedCone.exists_minimal_linearIndependent`](../../ReasLib/Geometry/Convex/Cone/Caratheodory.lean) | 3 → 1 | 有限并、原private删项和最小独立子族都从同一纯实模主接口恢复；来源存在F形状完整保留，公共证明未反用来源恢复。 |
| [OPTLIB-0358](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ClosedCone.lean#L105) `closed_conic_idp`<br>[OPTLIB-0359](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ClosedCone.lean#L155) `closed_conic`<br>[OPTLIB-0395](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/Farkas.lean#L295) `general_polyhedra_is_closed` | [`PointedCone.isClosed_hull_finset_image`](../../ReasLib/Geometry/Convex/Cone/Closed.lean) | 3 → 1 | 独立有限锥、任意有限锥和自由/非负混合有限生成集合的闭性共用一般Hausdorff实TVS finitehull owner；三个源陈述分别恢复。 |
| [OPTLIB-0367](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ConvexFunction.lean#L144) `Convex_first_order_condition_inverse`<br>[OPTLIB-0371](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ConvexFunction.lean#L225) `Convex_first_order_condition_inverse'` | [`convexOn_of_forall_linear_support`](../../ReasLib/Analysis/Convex/FirstOrder.lean) | 2 → 1 | 导数与梯度版支持条件都降为线性支持；公共逆命题不需要来源中未使用的可微性假设。 |
| [OPTLIB-0368](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ConvexFunction.lean#L189) `Convex_first_order_condition_iff`<br>[OPTLIB-0372](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ConvexFunction.lean#L233) `Convex_first_order_condition_iff'` | [`convexOn_iff_forall_fderiv_support`](../../ReasLib/Analysis/Convex/FirstOrder.lean) | 2 → 1 | 全局一阶条件的导数和梯度版本共享一个iff，分别恢复两个原式。 |
| [OPTLIB-0369](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ConvexFunction.lean#L194) `Convex_monotone_gradient`<br>[OPTLIB-0373](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ConvexFunction.lean#L238) `Convex_monotone_gradient'`<br>[OPTLIB-0374](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ConvexFunction.lean#L250) `monotone_gradient_convex'`<br>[OPTLIB-0375](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ConvexFunction.lean#L302) `monotone_gradient_iff_convex'`<br>[OPTLIB-0376](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ConvexFunction.lean#L306) `monotone_gradient_convex`<br>[OPTLIB-0377](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ConvexFunction.lean#L322) `montone_gradient_iff_convex` | [`convexOn_iff_monotone_fderiv`](../../ReasLib/Analysis/Convex/FirstOrder.lean) | 6 → 1 | 六个正向、逆向、iff以及导数/梯度陈述共享一般实赋范空间的单调配对iff，不引入Hilbert或有限维假设。 |
| [OPTLIB-0378](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ConvexFunction.lean#L340) `monotone_gradient_strict_convex`<br>[OPTLIB-0379](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ConvexFunction.lean#L434) `strict_convex_monotone_gradient`<br>[OPTLIB-0380](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ConvexFunction.lean#L486) `strict_convex_iff_monotone_gradient` | [`strictConvexOn_iff_strictMono_fderiv`](../../ReasLib/Analysis/Convex/FirstOrder.lean) | 3 → 1 | 严格凸性三方向共用严格单调配对iff，通过一维严格凸导数定理和注入仿射路径证明，恢复反向iff时取symm。 |
| [OPTLIB-0382](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/Farkas.lean#L73) `leq_tendsto_zero`<br>[OPTLIB-0383](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/Farkas.lean#L82) `geq_tendsto_zero` | [`le_of_tendsto`](https://github.com/leanprover-community/mathlib4/blob/c5ea00351c28e24afc9f0f84379aa41082b1188f/Mathlib/Topology/Order/OrderClosed.lean) | 2 → 1 | 两个符号方向经负号转换共享序极限闭性。 |
| [OPTLIB-0389](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/Farkas.lean#L123) `s_inter_t1_empty`<br>[OPTLIB-0390](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/Farkas.lean#L134) `s_inter_t2_empty`<br>[OPTLIB-0391](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/Farkas.lean#L146) `t1_inter_t2_empty` | [`Finset.disjoint_iff_inter_eq_empty`](https://github.com/leanprover-community/mathlib4/blob/c5ea00351c28e24afc9f0f84379aa41082b1188f/Mathlib/Data/Finset/Lattice/Lemmas.lean) | 3 → 1 | 三种具体Nat区间/平移不交集用同一Finset不交规范表达，原边界各自证明，仅旧编码来源恢复。 |
| [OPTLIB-0392](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/Farkas.lean#L160) `general_polyhedra_is_polyhedra_empty`<br>[OPTLIB-0393](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/Farkas.lean#L172) `general_polyhedra_is_polyhedra_ne`<br>[OPTLIB-0394](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/Farkas.lean#L286) `general_polyhedra_is_polyhedra` | [`Submodule.fg_iff_exists_fin_generating_family`](https://github.com/leanprover-community/mathlib4/blob/c5ea00351c28e24afc9f0f84379aa41082b1188f/Mathlib/RingTheory/Finiteness/Defs.lean) | 3 → 1 | empty、nonempty、general三入口合用既有finite-generating-family，不新增平行public表示。 |
| [OPTLIB-0396](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/Farkas.lean#L301) `Farkas`<br>[OPTLIB-0779](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Constrained_Problem.lean#L1201) `first_order_neccessary_general`<br>[OPTLIB-0780](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Constrained_Problem.lean#L1277) `first_order_neccessary_LICQ`<br>[OPTLIB-0786](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Constrained_Problem.lean#L1399) `first_order_neccessary_LinearCQ` | [`farkas_lemma_mixed`](../../ReasLib/Analysis/Convex/FarkasMixed.lean) | 4 → 1 | 混合Farkas分离/自由及非负乘子是四来源共享的数学核心；给定CQ、LICQ和仿射CQ先分别取得旧切锥等式，再经已验收779恢复KKT，不新增平行包装。四完整来源陈述并非彼此等价，各自全合同独立恢复。 |
| [OPTLIB-0398](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/FiniteDimensionalConvexFunctionsLocallyLipschitz.lean#L130) `Lipschitz_of_Bounded`<br>[OPTLIB-0399](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/FiniteDimensionalConvexFunctionsLocallyLipschitz.lean#L265) `Lipschitz_of_UpperBounded` | [`ConvexOn.exists_lipschitzOnWith_of_isBounded`](https://github.com/leanprover-community/mathlib4/blob/c5ea00351c28e24afc9f0f84379aa41082b1188f/Mathlib/Analysis/Convex/Continuous.lean) | 2 → 1 | 有界与仅有上界两个来源共用mathlib缩球Lipschitz存在接口；399先经整球有界性，398直接复用canonical。单元的有界性依赖只服务399恢复，不表示mathlib接口依赖新owner。保留r-ε及NNReal常数，Seminormed+T0仅在证明内构造同底层Normed实例。 |
| [OPTLIB-0400](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/FiniteDimensionalConvexFunctionsLocallyLipschitz.lean#L275) `LocallyLipschitzOn_of_UpperBounded`<br>[OPTLIB-0402](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/FiniteDimensionalConvexFunctionsLocallyLipschitz.lean#L438) `LocallyLipschitz_of_LocallyUpperBounded` | [`ConvexOn.continuousOn_tfae`](https://github.com/leanprover-community/mathlib4/blob/c5ea00351c28e24afc9f0f84379aa41082b1188f/Mathlib/Analysis/Convex/Continuous.lean) | 2 → 1 | 全域上界及逐点邻域上界都是canonical TFAE局部有界条件的特化；显式处理空集，不补t⊆s，来源402的FiniteDim实例即使证明不用仍保留。 |
| [OPTLIB-0407](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L27) `f_sub`<br>[OPTLIB-0413](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L70) `A_sub` | [`Set.image_subset_range`](https://github.com/leanprover-community/mathlib4/blob/c5ea00351c28e24afc9f0f84379aa41082b1188f/Mathlib/Data/Set/Image.lean) | 2 → 1 | 普通序列与包装结构的同一尾集/下界表示共享canonical接口；原不同参数和数据条件分别恢复。 |
| [OPTLIB-0408](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L32) `f_BddBelow`<br>[OPTLIB-0414](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L75) `A_BddBelow` | [`BddBelow.mono`](https://github.com/leanprover-community/mathlib4/blob/c5ea00351c28e24afc9f0f84379aa41082b1188f/Mathlib/Order/Bounds/Basic.lean) | 2 → 1 | 普通序列与包装结构的同一尾集/下界表示共享canonical接口；原不同参数和数据条件分别恢复。 |
| [OPTLIB-0409](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L36) `infle_of_le`<br>[OPTLIB-0436](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L239) `α_inequ'` | [`csInf_le_of_le`](https://github.com/leanprover-community/mathlib4/blob/c5ea00351c28e24afc9f0f84379aa41082b1188f/Mathlib/Order/ConditionallyCompleteLattice/Basic.lean) | 2 → 1 | 已入库与新来源同一一般条件完备序/极限接口，原statement/假设分别恢复，跨批canonical复用。 |
| [OPTLIB-0410](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L43) `BddAbove_inf_BddAbove`<br>[OPTLIB-0468](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L469) `fx_BddAbove`<br>[OPTLIB-0472](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L493) `hax` | [`BddAbove.range_mono`](https://github.com/leanprover-community/mathlib4/blob/c5ea00351c28e24afc9f0f84379aa41082b1188f/Mathlib/Order/Bounds/Image.lean) | 3 → 1 | 原基础与trace特化共用canonicalowner；陈述/数据各自完整恢复。加法/保序特化组合仍需所列LSC、innerlimit和pointwise支持依赖；逻辑投影不作为新增分析。 |
| [OPTLIB-0418](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L92) `A_converge`<br>[OPTLIB-0420](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L100) `lim_inf_def` | [`tendsto_atTop_ciSup`](https://github.com/leanprover-community/mathlib4/blob/c5ea00351c28e24afc9f0f84379aa41082b1188f/Mathlib/Topology/Order/MonotoneConvergence.lean) | 2 → 1 | 源存在极限与原choose值收敛共用单调ciSup收敛；choice数据419保留在独立单元，先418→419→420，声明及单元DAG无环。 |
| [OPTLIB-0421](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L104) `liminf_sup`<br>[OPTLIB-0432](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L207) `Aφ_sub` | [`Exists.choose_spec`](/Users/chenyi/.elan/toolchains/leanprover--lean4---v4.30.0/src/lean/Init/Classical.lean) | 2 → 1 | 原source陈述独立恢复；一般极限/choose规格跨不同表示复用同一canonicalowner。逻辑choose投影单列，不当分析定理压缩。 |
| [OPTLIB-0427](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L161) `α_left_converge`<br>[OPTLIB-0465](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L452) `fx_BddAbove_tendsto` | [`Filter.Tendsto.const_sub`](https://github.com/leanprover-community/mathlib4/blob/c5ea00351c28e24afc9f0f84379aa41082b1188f/Mathlib/Topology/Algebra/Group/Basic.lean) | 2 → 1 | 原source陈述独立恢复；一般极限/choose规格跨不同表示复用同一canonicalowner。逻辑choose投影单列，不当分析定理压缩。 |
| [OPTLIB-0435](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L233) `α_inequ''`<br>[OPTLIB-0443](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L279) `sinf_le_mem` | [`csInf_le`](https://github.com/leanprover-community/mathlib4/blob/c5ea00351c28e24afc9f0f84379aa41082b1188f/Mathlib/Order/ConditionallyCompleteLattice/Basic.lean) | 2 → 1 | 原记号包装不同、同一尾下确界性质完整恢复，保留所有量词与有界前提。 |
| [OPTLIB-0438](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L256) `ge_of_liminf`<br>[OPTLIB-0475](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L506) `inequ₂'`<br>[OPTLIB-0476](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L512) `inequ₂` | [`Filter.liminf_le_liminf`](https://github.com/leanprover-community/mathlib4/blob/c5ea00351c28e24afc9f0f84379aa41082b1188f/Mathlib/Order/LiminfLimsup.lean) | 3 → 1 | 原基础与trace特化共用canonicalowner；陈述/数据各自完整恢复。加法/保序特化组合仍需所列LSC、innerlimit和pointwise支持依赖；逻辑投影不作为新增分析。 |
| [OPTLIB-0442](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L275) `add_eq_add`<br>[OPTLIB-0452](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L356) `comp_point_tendsto_eq`<br>[OPTLIB-0471](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L491) `hax'`<br>[OPTLIB-0473](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L497) `hag'` | [`Eq.refl`](/Users/chenyi/.elan/toolchains/leanprover--lean4---v4.30.0/src/lean/Init/Prelude.lean) | 4 → 1 | 原基础与trace特化共用canonicalowner；陈述/数据各自完整恢复。加法/保序特化组合仍需所列LSC、innerlimit和pointwise支持依赖；逻辑投影不作为新增分析。 |
| [OPTLIB-0444](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L285) `add_le_sinf`<br>[OPTLIB-0445](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L298) `inf_ge_add` | [`le_csInf`](https://github.com/leanprover-community/mathlib4/blob/c5ea00351c28e24afc9f0f84379aa41082b1188f/Mathlib/Order/ConditionallyCompleteLattice/Basic.lean) | 2 → 1 | 原记号包装不同、同一尾下确界性质完整恢复，保留所有量词与有界前提。 |
| [OPTLIB-0447](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L309) `add_liminf_ge_liminf_add`<br>[OPTLIB-0481](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L532) `inequ₃'''`<br>[OPTLIB-0482](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L536) `inequ₃` | [`le_liminf_add`](https://github.com/leanprover-community/mathlib4/blob/c5ea00351c28e24afc9f0f84379aa41082b1188f/Mathlib/Topology/Algebra/Order/LiminfLimsup.lean) | 3 → 1 | 原基础与trace特化共用canonicalowner；陈述/数据各自完整恢复。加法/保序特化组合仍需所列LSC、innerlimit和pointwise支持依赖；逻辑投影不作为新增分析。 |
| [OPTLIB-0448](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L325) `point_eventually`<br>[OPTLIB-0449](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L336) `point_tendsto`<br>[OPTLIB-0453](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L359) `comp_point_tendsto` | [`Filter.Tendsto.eventually`](https://github.com/leanprover-community/mathlib4/blob/c5ea00351c28e24afc9f0f84379aa41082b1188f/Mathlib/Order/Filter/Tendsto.lean) | 3 → 1 | 普通轨道和原comp数据子列共用Tendsto事件拉回；source comp体/StrictMono参数分别保留。 |
| [OPTLIB-0454](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L366) `le_liminf_of_lowerSemicontinuous`<br>[OPTLIB-0477](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L518) `inequ₃1` | [`Filter.le_liminf_iff`](https://github.com/leanprover-community/mathlib4/blob/c5ea00351c28e24afc9f0f84379aa41082b1188f/Mathlib/Order/LiminfLimsup.lean) | 2 → 1 | 原基础与trace特化共用canonicalowner；陈述/数据各自完整恢复。加法/保序特化组合仍需所列LSC、innerlimit和pointwise支持依赖；逻辑投影不作为新增分析。 |
| [OPTLIB-0456](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L393) `f_converge_BddAbove`<br>[OPTLIB-0466](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L457) `fx_BddAbove'`<br>[OPTLIB-0474](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L499) `hag` | [`Filter.Tendsto.bddAbove_range`](https://github.com/leanprover-community/mathlib4/blob/c5ea00351c28e24afc9f0f84379aa41082b1188f/Mathlib/Topology/Order/LiminfLimsup.lean) | 3 → 1 | 原基础与trace特化共用canonicalowner；陈述/数据各自完整恢复。加法/保序特化组合仍需所列LSC、innerlimit和pointwise支持依赖；逻辑投影不作为新增分析。 |
| [OPTLIB-0458](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L402) `liminf_eq`<br>[OPTLIB-0478](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L521) `inequ₃2`<br>[OPTLIB-0480](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L529) `inequ₃3'` | [`Filter.Tendsto.liminf_eq`](https://github.com/leanprover-community/mathlib4/blob/c5ea00351c28e24afc9f0f84379aa41082b1188f/Mathlib/Topology/Order/LiminfLimsup.lean) | 3 → 1 | 原基础与trace特化共用canonicalowner；陈述/数据各自完整恢复。加法/保序特化组合仍需所列LSC、innerlimit和pointwise支持依赖；逻辑投影不作为新增分析。 |
| [OPTLIB-0463](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L443) `inequ₁`<br>[OPTLIB-0467](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L462) `fx_BddAbove''` | [`is_subgradient_at_coe_iff`](../../ReasLib/Analysis/Convex/Subgradient.lean) | 2 → 1 | 两种原支持不等式/原闭图与单点评价视图共享owner，原陈述逐项恢复，不产生互相调用循环。 |
| [OPTLIB-0483](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L542) `inequ₄`<br>[OPTLIB-0484](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/ImageSubgradientClosed.lean#L549) `Image_subgradient_closed` | [`isClosed_graph_subdifferentialWithinAt`](../../ReasLib/Analysis/Convex/SubdifferentialWithin/ClosedGraph.lean) | 2 → 1 | 两种原支持不等式/原闭图与单点评价视图共享owner，原陈述逐项恢复，不产生互相调用循环。 |
| [OPTLIB-0486](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/StronglyConvex.lean#L22) `Strongly_Convex_Bound`<br>[OPTLIB-0487](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/StronglyConvex.lean#L35) `stronglyConvexOn_def` | [`StrongConvexOn`](https://github.com/leanprover-community/mathlib4/blob/c5ea00351c28e24afc9f0f84379aa41082b1188f/Mathlib/Analysis/Convex/Strong.lean) | 2 → 1 | 两个原结论仅是既有强凸定义的消去与构造；共用定义owner，单列为定义复用，不计为新/既有公共定理。 |
| [OPTLIB-0488](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/StronglyConvex.lean#L49) `Strongly_Convex_Unique_Minima`<br>[OPTLIB-0719](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/Proximal.lean#L346) `prox_unique_of_convex` | [`StrictConvexOn.eq_of_isMinOn`](https://github.com/leanprover-community/mathlib4/blob/c5ea00351c28e24afc9f0f84379aa41082b1188f/Mathlib/Analysis/Convex/Function.lean) | 2 → 1 | StrongConvex source uniqueness and proximal convex uniqueness both reduce to existing strict-convex minimizer uniqueness, using the already integrated centered quadratic theorem for the latter. |
| [OPTLIB-0490](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/StronglyConvex.lean#L133) `Strong_Convex_lower`<br>[OPTLIB-0491](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/StronglyConvex.lean#L144) `Lower_Strong_Convex`<br>[OPTLIB-0492](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/StronglyConvex.lean#L157) `Strong_Convex_iff_lower` | [`strongConvexOn_iff_monotone_fderiv`](../../ReasLib/Analysis/Convex/StrongConvex.lean) | 3 → 1 | 正反方向和iff合到连续线性泛函导数版强单调iff，任意实m且无需完备性；原内积梯度陈述分别运输恢复。 |
| [OPTLIB-0498](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/Subgradient.lean#L70) `mem_SubderivAt`<br>[OPTLIB-0526](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/Subgradient.lean#L407) `SubderivAt_zero` | [`euclideanSubdifferentialAt`](../../ReasLib/Analysis/Convex/EuclideanSubdifferential.lean) | 2 → 1 | Two raw membership/definition identities reuse the existing Euclidean definition owner, separately from mathematical theorem consolidation. |
| [OPTLIB-0499](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/Subgradient.lean#L73) `hasSubgradientWithinAt_univ`<br>[OPTLIB-0501](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/Subgradient.lean#L80) `SubderivAt_SubderivWithinAt`<br>[OPTLIB-0721](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/Proximal.lean#L399) `Subderivat_eq_SubderivWithinAt_univ` | [`euclideanSubdifferentialWithinAt_univ`](../../ReasLib/Analysis/Convex/EuclideanSubdifferentialWithin.lean) | 3 → 1 | Three predicate/set whole-space forms share the same vector within-univ set equality; the later proximal helper introduces no new owner. |
| [OPTLIB-0502](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/Subgradient.lean#L93) `HasSubgradientAt_HasBanachSubgradientAt`<br>[OPTLIB-0503](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/Subgradient.lean#L105) `HasBanachSubgradientAt_HasSubgradientAt` | [`mem_euclideanSubdifferentialAt_iff`](../../ReasLib/Analysis/Convex/EuclideanSubdifferential.lean) | 2 → 1 | Reuse existing global Riesz membership bridge; source inverse retains CompleteSpace, no new inverse wrapper. |
| [OPTLIB-0504](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/Subgradient.lean#L117) `HasSubgradientWithinAt_HasBanachSubgradientWithinAt`<br>[OPTLIB-0505](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/Subgradient.lean#L129) `HasBanachSubgradientWithinAt_HasSubgradientWithinAt` | [`mem_euclideanSubdifferentialWithinAt_iff`](../../ReasLib/Analysis/Convex/EuclideanSubdifferentialWithin.lean) | 2 → 1 | One within preimage membership bridge covers forward and inverse source versions; forward core needs no CompleteSpace. |
| [OPTLIB-0506](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/Subgradient.lean#L148) `SubderivAt.congr`<br>[OPTLIB-0507](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/Subgradient.lean#L151) `SubderivWithinAt.congr`<br>[OPTLIB-0508](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/Subgradient.lean#L157) `SubderivWithinAt.congr_of_mem`<br>[OPTLIB-0509](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/Subgradient.lean#L160) `SubderivAt.congr_mono` | [`subdifferentialWithinAt_congr`](../../ReasLib/Analysis/Convex/SubdifferentialWithin/BasicProperties.lean) | 4 → 1 | Function agreement on the support domain and at the base point gives one continuous-dual congruence, covering four source restrictions. |
| [OPTLIB-0515](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/Subgradient.lean#L244) `SubderivWithinAt.Nonempty`<br>[OPTLIB-0516](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/Subgradient.lean#L255) `SubderivAt.nonempty` | [`ConvexOn.euclideanSubdifferentialWithinAt_nonempty`](../../ReasLib/Analysis/Convex/EuclideanSubdifferentialWithin/Existence.lean) | 2 → 1 | Transport existing continuous-dual support existence via Riesz surjectivity; only point continuity at an interior point, preserving Set.Nonempty versus subtype Nonempty. |
| [OPTLIB-0520](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/Subgradient.lean#L382) `HasSubgradientAt_zero_of_isMinOn`<br>[OPTLIB-0521](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/Subgradient.lean#L385) `isMinOn_of_HasSubgradentAt_zero`<br>[OPTLIB-0522](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/Subgradient.lean#L390) `HasSubgradientAt_zero_iff_isMinOn`<br>[OPTLIB-0523](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/Subgradient.lean#L394) `HasSubgradientWithinAt_zero_of_isMinOn`<br>[OPTLIB-0524](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/Subgradient.lean#L398) `isMinOn_of_HasSubgradentWithinAt_zero`<br>[OPTLIB-0525](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/Subgradient.lean#L403) `HasSubgradientWithinAt_zero_iff_isMinOn`<br>[OPTLIB-0527](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/Subgradient.lean#L409) `first_order_convex_iff_subgradient` | [`zero_mem_subdifferentialWithinAt_iff`](../../ReasLib/Analysis/Convex/SubdifferentialWithin/Basic.lean) | 7 → 1 | Seven source optimality directions/iffs share one continuous-dual zero support iff IsMinOn. No convexity, continuity, completeness or base membership. |
| [OPTLIB-0528](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/Subgradient.lean#L432) `HasSubgradientAt.pos_smul`<br>[OPTLIB-0529](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Convex/Subgradient.lean#L440) `SubderivAt.pos_smul` | [`subdifferentialWithinAt_pos_smul`](../../ReasLib/Analysis/Convex/SubdifferentialWithin/Scalar.lean) | 2 → 1 | One within continuous-dual positive scaling equality covers original predicate and vector set forms; c>0 essential for arbitrary domains. |
| [OPTLIB-0535](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L47) `HasGradientAtFilter.comp`<br>[OPTLIB-0538](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L65) `HasGradientWithinAt.comp_of_mem` | [`HasGradientAtFilter.comp`](../../ReasLib/Analysis/Calculus/Gradient/Comp.lean) | 2 → 1 | 通用 filter.comp 同时承接任意 filter 原式和 nhdsWithin 的 Tendsto 特化，不增加集合成员假设。 |
| [OPTLIB-0541](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L85) `HasGradientAtFilter.const_smul`<br>[OPTLIB-0545](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L106) `HasGradientAtFilter.const_smul'` | [`HasGradientAtFilter.const_smul`](../../ReasLib/Analysis/Calculus/Gradient/SMul.lean) | 2 → 1 | 泛型原式与实数特化共享同一 RCLike 接口；原两式分别恢复 |
| [OPTLIB-0542](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L92) `HasGradientWithinAt.const_smul`<br>[OPTLIB-0546](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L109) `HasGradientWithinAt.const_smul'` | [`HasGradientWithinAt.const_smul`](../../ReasLib/Analysis/Calculus/Gradient/SMul.lean) | 2 → 1 | 泛型原式与实数特化共享同一 RCLike 接口；原两式分别恢复 |
| [OPTLIB-0543](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L96) `HasGradientAt.const_smul`<br>[OPTLIB-0547](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L113) `HasGradientAt.const_smul'` | [`HasGradientAt.const_smul`](../../ReasLib/Analysis/Calculus/Gradient/SMul.lean) | 2 → 1 | 泛型原式与实数特化共享同一 RCLike 接口；原两式分别恢复 |
| [OPTLIB-0544](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L100) `gradient_const_smul`<br>[OPTLIB-0548](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L117) `gradient_const_smul'` | [`gradient_const_smul`](../../ReasLib/Analysis/Calculus/Gradient/SMul.lean) | 2 → 1 | 泛型原式与实数特化共享同一 RCLike 接口；原两式分别恢复 |
| [OPTLIB-0571](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L253) `HasGradientAt.sub`<br>[OPTLIB-0628](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Lemmas.lean#L377) `sub_normsquare_gradient` | [`HasGradientAt.sub`](../../ReasLib/Analysis/Calculus/Gradient/Add.lean) | 2 → 1 | Calculation 的一般差法则与 Lemmas 的扣除平方范数结论共用 HasGradientAt.sub；后者先用统一平方范数梯度，再调用前批差法则。跨批次只计一个公共接口。 |
| [OPTLIB-0581](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L301) `equiv_lemma_mul`<br>[OPTLIB-0588](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L347) `equiv_lemma_mul_const`<br>[OPTLIB-0592](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L366) `equiv_lemma_const_mul` | [`SemilinearMapClass.map_smul_inv`](https://github.com/leanprover-community/mathlib4/blob/c5ea00351c28e24afc9f0f84379aa41082b1188f/Mathlib/Algebra/Module/LinearMap/Defs.lean)<br>[`map_add`](https://github.com/leanprover-community/mathlib4/blob/c5ea00351c28e24afc9f0f84379aa41082b1188f/Mathlib/Algebra/Group/Hom/Defs.lean) | 3 → 2 | 0581 用加法映射与逆标量运输组合；0588/0592 共用逆标量运输。零新增，全部原式分别恢复。 |
| [OPTLIB-0582](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L306) `HasGradientAt.mul`<br>[OPTLIB-0585](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L328) `HasGradientAt.mul'` | [`HasGradientAt.mul`](../../ReasLib/Analysis/Calculus/Gradient/Mul.lean) | 2 → 1 | 泛型与实数 HasGradientAt 乘积规则共用同一公共方法。 |
| [OPTLIB-0583](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L313) `HasGradientWithinAt.mul`<br>[OPTLIB-0586](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L332) `HasGradientWithinAt.mul'` | [`HasGradientWithinAt.mul`](../../ReasLib/Analysis/Calculus/Gradient/Mul.lean) | 2 → 1 | 泛型与实数 HasGradientWithinAt 乘积规则共用同一公共方法；不要求额外 UniqueDiffWithinAt。 |
| [OPTLIB-0589](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L350) `HasGradientWithinAt.mul_const`<br>[OPTLIB-0596](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L387) `HasGradientWithinAt.mul_const'` | [`HasGradientWithinAt.mul_const`](../../ReasLib/Analysis/Calculus/Gradient/SMul.lean) | 2 → 1 | 泛型原式与实数特化共享同一 RCLike 接口；原两式分别恢复 |
| [OPTLIB-0590](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L356) `HasGradientAt.mul_const`<br>[OPTLIB-0597](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L391) `HasGradientAt.mul_const'` | [`HasGradientAt.mul_const`](../../ReasLib/Analysis/Calculus/Gradient/SMul.lean) | 2 → 1 | 泛型原式与实数特化共享同一 RCLike 接口；原两式分别恢复 |
| [OPTLIB-0591](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L362) `gradient_mul_const`<br>[OPTLIB-0598](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L395) `gradient_mul_const'` | [`gradient_mul_const`](../../ReasLib/Analysis/Calculus/Gradient/SMul.lean) | 2 → 1 | 泛型原式与实数特化共享同一 RCLike 接口；原两式分别恢复 |
| [OPTLIB-0593](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L369) `HasGradientWithinAt.const_mul`<br>[OPTLIB-0599](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L399) `HasGradientWithinAt.const_mul'` | [`HasGradientWithinAt.const_mul`](../../ReasLib/Analysis/Calculus/Gradient/SMul.lean) | 2 → 1 | 泛型原式与实数特化共享同一 RCLike 接口；原两式分别恢复 |
| [OPTLIB-0594](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L375) `HasGradientAt.const_mul`<br>[OPTLIB-0600](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L403) `HasGradientAt.const_mul'` | [`HasGradientAt.const_mul`](../../ReasLib/Analysis/Calculus/Gradient/SMul.lean) | 2 → 1 | 泛型原式与实数特化共享同一 RCLike 接口；原两式分别恢复 |
| [OPTLIB-0595](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L381) `gradient_const_mul`<br>[OPTLIB-0601](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Calculation.lean#L407) `gradient_const_mul'` | [`gradient_const_mul`](../../ReasLib/Analysis/Calculus/Gradient/SMul.lean) | 2 → 1 | 泛型原式与实数特化共享同一 RCLike 接口；原两式分别恢复 |
| [OPTLIB-0604](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/GradientDiv.lean#L41) `Simplifying₁`<br>[OPTLIB-0606](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/GradientDiv.lean#L80) `div_div_mul` | [`one_div_le_one_div_of_le`](https://github.com/leanprover-community/mathlib4/blob/c5ea00351c28e24afc9f0f84379aa41082b1188f/Mathlib/Algebra/Order/Field/Basic.lean) | 2 → 1 | 两个正分母倒数序界均由同一反序定理经范数乘积/除法规范化恢复，两个原式及所有假设分别保留。 |
| [OPTLIB-0609](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Lemmas.lean#L100) `ContinuousAt_Convergence`<br>[OPTLIB-0610](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Lemmas.lean#L117) `Convergence_ContinuousAt`<br>[OPTLIB-0611](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Lemmas.lean#L140) `ContinuousAt_iff_Convergence` | [`Metric.continuousAt_iff_forall_closedBall`](../../ReasLib/Topology/MetricSpace/Continuity.lean) | 3 → 1 | 闭球 epsilon-delta 的两个方向与 iff 共用一个伪度量空间接口，保留非严格边界。 |
| [OPTLIB-0613](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Lemmas.lean#L153) `continuous_positive_neighborhood`<br>[OPTLIB-0614](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Lemmas.lean#L162) `continuous_positive_direction`<br>[OPTLIB-0758](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Constrained_Problem.lean#L588) `inactive_constraint_one`<br>[OPTLIB-0760](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Constrained_Problem.lean#L621) `inactive_constraint` | [`Filter.Tendsto.eventually_const_lt`](https://github.com/leanprover-community/mathlib4/blob/c5ea00351c28e24afc9f0f84379aa41082b1188f/Mathlib/Topology/Order/OrderClosed.lean) | 4 → 1 | 可行点的inactive约束严格正，连续保严格不等式沿射线恢复闭区间上正性；不增加Complete。 组合逐约束正性与有限共同区间；空inactive集显式处理，不增加非空或Complete。 |
| [OPTLIB-0616](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Lemmas.lean#L207) `HasFDeriv_Convergence`<br>[OPTLIB-0617](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Lemmas.lean#L229) `Convergence_HasFDeriv`<br>[OPTLIB-0618](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Lemmas.lean#L248) `HasFDeriv_iff_Convergence_Point`<br>[OPTLIB-0619](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Lemmas.lean#L257) `HasFDeriv_iff_Convergence` | [`hasFDerivAt_iff_forall_norm_sub_le`](../../ReasLib/Analysis/Calculus/FDeriv/Estimates.lean) | 4 → 1 | 导数余项估计的双方向、点级和函数级版本统一为任意标量/陪域的一个 iff，不增加完备性。 |
| [OPTLIB-0620](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Lemmas.lean#L274) `HasGradient_Convergence`<br>[OPTLIB-0621](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Lemmas.lean#L283) `Convergence_HasGradient`<br>[OPTLIB-0622](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Lemmas.lean#L289) `HasGradient_iff_Convergence_Point`<br>[OPTLIB-0623](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Lemmas.lean#L297) `HasGradient_iff_Convergence` | [`hasGradientAt_iff_forall_norm_sub_le`](../../ReasLib/Analysis/Calculus/Gradient/Estimates.lean) | 4 → 1 | 四条梯度余项结论经同一 Riesz 配对桥接复用一个 iff；原式分别恢复。 |
| [OPTLIB-0624](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Lemmas.lean#L304) `gradient_norm_sq_eq_two_self`<br>[OPTLIB-0626](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Lemmas.lean#L334) `gradient_of_const_mul_norm`<br>[OPTLIB-0627](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Lemmas.lean#L343) `gradient_of_sq` | [`hasGradientAt_const_mul_norm_sub_sq`](../../ReasLib/Analysis/Calculus/Gradient/Quadratic.lean) | 3 → 1 | 平方范数、半系数和平移平方范数共用任意实系数与中心公式，允许零/负系数。 |
| [OPTLIB-0629](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Lemmas.lean#L391) `gradient_continuous_of_contdiffat`<br>[OPTLIB-0630](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Lemmas.lean#L408) `gradient_continuous_of_contdiffon`<br>[OPTLIB-0752](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Constrained_Problem.lean#L476) `contdiff_equiv` | [`ContDiffAt.continuousAt_gradient`](../../ReasLib/Analysis/Calculus/Gradient/ContDiff.lean) | 3 → 1 | 取c′=gradient c，连续性复用已经入库的C¹梯度连续接口；邻域梯度证据用ContDiffAt.eventually。与0629/0630跨批次共享已存在owner，不新增公共定理。 |
| [OPTLIB-0631](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Lemmas.lean#L433) `expansion`<br>[OPTLIB-0632](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Lemmas.lean#L467) `general_expansion`<br>[OPTLIB-0633](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Lemmas.lean#L502) `lagrange` | [`exists_hasGradientAt_eq_sub_on_segment`](../../ReasLib/Analysis/Calculus/Gradient/MeanValue.lean) | 3 → 1 | 三条均值式共享只要求闭线段上梯度的局部均值接口，消去来源多余的连续梯度与非零方向条件。 |
| [OPTLIB-0647](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Subdifferential.lean#L129) `subdifferential_subset`<br>[OPTLIB-0653](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Subdifferential.lean#L389) `first_order_optimality_condition'` | [`euclideanFrechetSubdifferentialAt_subset_limiting`](../../ReasLib/Analysis/Calculus/EuclideanLimitingSubdifferential.lean) | 2 → 1 | 647 is direct Frechet-to-limiting inclusion;653 first applies local-minimum zero rule652 and then the same inclusion. This sharedprimary requires both separately listed supporting dependencies. |
| [OPTLIB-0657](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Subdifferential.lean#L476) `f_subdiff_add_smooth`<br>[OPTLIB-0659](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Subdifferential.lean#L495) `f_subdiff_add'` | [`HasFDerivAt.mem_frechetSubdifferentialAt_add_iff`](../../ReasLib/Analysis/Calculus/FrechetSubdifferential/Smooth.lean) | 2 → 1 | 657 is point translation membership;659 uses the same point interface at x,chooses g'x as support via654,and uses addition650 forreverse decomposition. No claim the single target alone supplies allsupportingfacts. |
| [OPTLIB-0658](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Subdifferential.lean#L480) `f_subdiff_prox`<br>[OPTLIB-0661](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Subdifferential.lean#L686) `f_subdiff_smul_prox`<br>[OPTLIB-0662](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Differential/Subdifferential.lean#L690) `rela_proximal_operator_partial` | [`sub_mem_euclideanFrechetSubdifferentialAt_of_mem_prox`](../../ReasLib/Optimization/Proximal/Nonconvex.lean) | 3 → 1 | The common canonicalprox necessary condition yields vector Frechet support.658is direct,661 additionally usespositive inverse scaling651,662 additionally usesFrechet-to-limiting inclusion647. Originalthreefullcontracts andComplete preserved;oneprimary isshared butnotindependentlysufficientforallsource certificates. |
| [OPTLIB-0676](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/KL.lean#L190) `const_mul_edist_ge_one`<br>[OPTLIB-0679](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/KL.lean#L284) `real_geq_ennreal_ofreal_geq` | [`mul_le_mul'`](https://github.com/leanprover-community/mathlib4/blob/c5ea00351c28e24afc9f0f84379aa41082b1188f/Mathlib/Algebra/Order/Monoid/Unbundled/Basic.lean) | 2 → 1 | Bothproductinequalities usecanonical multiplication monotonicity;676 additionally inversepositivec cancellation,679ofRealmonotonicity. Infinityrequiresnofinitenessassumption.Originalapos remains. |
| [OPTLIB-0687](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/L1Space.lean#L61) `sigma_orthogonal_same_index`<br>[OPTLIB-0688](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/L1Space.lean#L64) `sigma_orthogonal_diff_index`<br>[OPTLIB-0689](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/L1Space.lean#L67) `sigma_apply_basis` | [`Module.Basis.constrL_basis`](https://github.com/leanprover-community/mathlib4/blob/c5ea00351c28e24afc9f0f84379aa41082b1188f/Mathlib/Topology/Algebra/Module/FiniteDimension.lean) | 3 → 1 | Threeoriginalbasisimages arefullcanonicalconstrL_basis specialized atsame/differentcoordinates orwholePiLpvalue. Wholelambda translatedbytoLpinversebijection,notjustone-waypointwiseweakening. |
| [OPTLIB-0695](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/Lsmooth.lean#L49) `lipschitz_continuous_upper_bound`<br>[OPTLIB-0697](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/Lsmooth.lean#L146) `lipschitz_continuos_upper_bound'` | [`is_l_smooth_on.upper_bound`](../../ReasLib/Analysis/Calculus/LSmooth/UpperBound.lean) | 2 → 1 | 一般Fréchet导数与Hilbert梯度的二次上界共用canonical fderiv模型；provided场仅在来源层识别。 |
| [OPTLIB-0700](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/Lsmooth.lean#L241) `convex_to_lower`<br>[OPTLIB-0701](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/Lsmooth.lean#L403) `lipschitz_to_lower`<br>[OPTLIB-0702](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/Lsmooth.lean#L410) `lower_iff_lipschitz`<br>[OPTLIB-0703](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/Lsmooth.lean#L415) `lipshictz_iff_lnorm_sub_convex`<br>[OPTLIB-0704](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/Lsmooth.lean#L425) `lower_iff_lnorm_sub_convex` | [`convexOn_quadratic_sub_iff_gradient_cocoercive`](../../ReasLib/Analysis/Calculus/LSmooth/Cocoercive.lean)<br>[`is_l_smooth_on_univ_iff_gradient_cocoercive`](../../ReasLib/Analysis/Calculus/LSmooth/Cocoercive.lean) | 5 → 2 | 偏移凸性、光滑性和余强制性五个原方向/iff由两个公共iff恢复；0703同时组合两个目标，诚实计5→2多对多，保留全空间与正常数。 |
| [OPTLIB-0706](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/MinimaClosedFunction.lean#L68) `IsMinOn.of_isCompact_preimage`<br>[OPTLIB-0707](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/MinimaClosedFunction.lean#L94) `IsCompact_isMinOn_of_isCompact_preimage` | [`LowerSemicontinuous.nonempty_isCompact_isMinOn_of_isCompact_sublevel`](../../ReasLib/Topology/Semicontinuity/CompactMinimizers.lean) | 2 → 1 | One compact nonempty sublevel gives nonempty and compact global minimizer set. Generalize source CompleteLinearOrder/DenselyOrdered/first-countable/order-topology assumptions to only a topology on E and LinearOrder F, so the same core genuinely applies to real proximal objectives. |
| [OPTLIB-0713](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/Proximal.lean#L46) `prox_set_compact_of_lowersemi`<br>[OPTLIB-0715](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/Proximal.lean#L307) `prox_well_define` | [`prox_toEReal_nonempty_isCompact_of_lowerSemicontinuous_bddBelow`](../../ReasLib/Optimization/Proximal/Real/Existence.lean) | 2 → 1 | One lsc bounded-below proximal nonempty/compact interface uses the compact-sublevel owner; no inner product or completeness required. |
| [OPTLIB-0714](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/Proximal.lean#L166) `prox_set_compact_of_convex`<br>[OPTLIB-0716](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/Proximal.lean#L313) `prox_well_define_convex` | [`prox_eq_singleton_of_proper_closed_convex`](../../ReasLib/Optimization/Proximal/Basic.lean) | 2 → 1 | Existing proper closed convex singleton gives compactness/nonemptiness and existence for the real-valued continuous source. |
| [OPTLIB-0722](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/Proximal.lean#L414) `proximal_shift`<br>[OPTLIB-0723](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/Proximal.lean#L446) `proximal_scale` | [`proximal_mapping_scaling_translation`](../../ReasLib/Optimization/Proximal/Basic.lean) | 2 → 1 | Affine inverse-image equality recovers shift/dilation and scaled inverse dilation; retain t≠0 including negative dilation in0722. |
| [OPTLIB-0724](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/Proximal.lean#L491) `proximal_add_linear`<br>[OPTLIB-0725](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/Proximal.lean#L512) `proximal_add_sq` | [`proximal_mapping_quadratic_perturbation`](../../ReasLib/Optimization/Proximal/Basic.lean) | 2 → 1 | Linear and positive centered quadratic perturbations share the existing uncentered quadratic-linear formula; finite additive constant eliminated by existing prox_add_const. |
| [OPTLIB-0726](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/Proximal.lean#L550) `prox_iff_subderiv`<br>[OPTLIB-0729](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/Proximal.lean#L628) `prox_iff_subderiv_smul` | [`mem_prox_toEReal_iff_dual_subgradient`](../../ReasLib/Optimization/Proximal/Real/Optimality.lean) | 2 → 1 | Continuous-dual KKT combines continuous quadratic-first sum, point singleton and zero optimality. NoComplete/Proper; positive scaling source recovered by support scaling. |
| [OPTLIB-0727](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/Proximal.lean#L585) `prox_iff_grad`<br>[OPTLIB-0728](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Function/Proximal.lean#L604) `prox_iff_grad_smul` | [`mem_prox_toEReal_iff_fderiv_eq`](../../ReasLib/Optimization/Proximal/Real/Optimality.lean) | 2 → 1 | Point HasFDerivAt suffices for derivative equation; two global source gradient variants recover, nonnegative scaling never divides t so t=0 remains valid. |
| [OPTLIB-0745](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Constrained_Problem.lean#L152) `IsLinear_iff'`<br>[OPTLIB-0781](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Constrained_Problem.lean#L1299) `LinearCQ_linear_constraint_eq`<br>[OPTLIB-0783](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Constrained_Problem.lean#L1315) `LinearCQ_linear_constraint_ineq` | [`real_inner_comm`](https://github.com/leanprover-community/mathlib4/blob/c5ea00351c28e24afc9f0f84379aa41082b1188f/Mathlib/Analysis/InnerProductSpace/Basic.lean) | 3 → 1 | LinearCQ字段抽取与既有inner交换表示桥；原affine常数b保留，明确不声称新数学定理。 |
| [OPTLIB-0748](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Constrained_Problem.lean#L199) `posTangentCone_localmin_inner_pos`<br>[OPTLIB-0749](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Constrained_Problem.lean#L391) `linearized_feasible_directions_contain_tagent_cone`<br>[OPTLIB-0750](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Constrained_Problem.lean#L462) `local_Minimum_TangentCone`<br>[OPTLIB-0751](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Constrained_Problem.lean#L467) `local_Minimum_TangentCone'`<br>[OPTLIB-0776](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Constrained_Problem.lean#L1154) `local_Minimum_constraint_qualification_descent_direction'`<br>[OPTLIB-0777](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Constrained_Problem.lean#L1162) `local_Minimum_constraint_qualification_descent_direction''` | [`IsLocalMinOn.hasFDerivWithinAt_nonneg`](https://github.com/leanprover-community/mathlib4/blob/c5ea00351c28e24afc9f0f84379aa41082b1188f/Mathlib/Analysis/Calculus/LocalExtr/Basic.lean) | 6 → 1 | 给定旧序列cone与线性化方向相等后复用已验收必要条件；保留原全域Differentiable，不加入LICQ。 |
| [OPTLIB-0756](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Constrained_Problem.lean#L544) `LICQ_nhds_grad`<br>[OPTLIB-0759](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Constrained_Problem.lean#L597) `exist_forall_forall_exist` | [`Filter.eventually_all_finset`](https://github.com/leanprover-community/mathlib4/blob/c5ea00351c28e24afc9f0f84379aa41082b1188f/Mathlib/Order/Filter/Finite.lean) | 2 → 1 | 有限eventually全称交换提取共同正半径，再取半径一半保留闭区间右端点；保留原Nonempty。 |
| [OPTLIB-0765](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Constrained_Problem.lean#L717) `inj_iff_full_finrank`<br>[OPTLIB-0766](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Constrained_Problem.lean#L727) `inj_transpose_iff_inj_of_sq`<br>[OPTLIB-0767](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Constrained_Problem.lean#L732) `LICQ_injM` | [`LinearMap.ker_eq_bot_iff_range_eq_top_of_finrank_eq_finrank`](https://github.com/leanprover-community/mathlib4/blob/c5ea00351c28e24afc9f0f84379aa41082b1188f/Mathlib/LinearAlgebra/FiniteDimensional/Lemmas.lean) | 3 → 1 | 任意正交满秩矩阵块的单射性经堆叠矩阵、方阵核/像条件和两种Gram秩等式组合；非LICQ/非梯度限定，Gram等式仅辅助，原binder次序保持。 |
| [OPTLIB-0774](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Constrained_Problem.lean#L996) `LICQ_linearized_feasible_directions_sub_posTangentCone`<br>[OPTLIB-0775](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Constrained_Problem.lean#L1140) `LICQ_linearized_feasible_directions_eq_posTangentCone` | [`HasDerivAt.tendsto_slope_zero_right`](https://github.com/leanprover-community/mathlib4/blob/c5ea00351c28e24afc9f0f84379aa41082b1188f/Mathlib/Analysis/Calculus/Deriv/Slope.lean)<br>[`HasStrictFDerivAt.eventually_right_inverse`](https://github.com/leanprover-community/mathlib4/blob/c5ea00351c28e24afc9f0f84379aa41082b1188f/Mathlib/Analysis/Calculus/InverseFunctionTheorem/FDeriv.lean)<br>[`HasStrictFDerivAt.localInverse_apply_image`](https://github.com/leanprover-community/mathlib4/blob/c5ea00351c28e24afc9f0f84379aa41082b1188f/Mathlib/Analysis/Calculus/InverseFunctionTheorem/FDeriv.lean)<br>[`HasStrictFDerivAt.to_localInverse`](https://github.com/leanprover-community/mathlib4/blob/c5ea00351c28e24afc9f0f84379aa41082b1188f/Mathlib/Analysis/Calculus/InverseFunctionTheorem/FDeriv.lean) | 2 → 4 | LICQ补核后用canonical局部逆的取值、右逆、逆导数和斜率极限完整构造4.13序列切锥见证；子集和相等两来源共用四接口组合，不能记为二合一。反向用已验收必要条件，无v非零新假设。 |
| [OPTLIB-0790](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/OptimalityConditionOfUnconstrainedProblem.lean#L112) `first_order_convex`<br>[OPTLIB-0791](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/OptimalityConditionOfUnconstrainedProblem.lean#L127) `first_order_convex_iff`<br>[OPTLIB-0805](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Weak_Duality.lean#L130) `weak_duality`<br>[OPTLIB-0806](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Weak_Duality.lean#L153) `weak_duality_aux`<br>[OPTLIB-0807](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Weak_Duality.lean#L172) `weak_duality'`<br>[OPTLIB-0812](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Weak_Duality.lean#L255) `KKT_multipliers_inf_value_aux`<br>[OPTLIB-0813](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Weak_Duality.lean#L284) `KKT_multipliers_inf_value`<br>[OPTLIB-0814](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Weak_Duality.lean#L301) `KKT_multipliers_dual_feasible`<br>[OPTLIB-0815](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Weak_Duality.lean#L319) `optimal_multipliers_solution_dual_problem` | [`ConvexOn.isMinOn_univ_iff_fderiv_eq_zero`](../../ReasLib/Analysis/Convex/Optimality.lean)<br>[`lagrangian_dual_objective_eq_of_isMinOn_of_penalty_eq_zero`](../../ReasLib/Optimization/Duality/Lagrangian.lean)<br>[`lagrangian_dual_objective_le_sInf_of_penalty_nonpos`](../../ReasLib/Optimization/Duality/Lagrangian.lean) | 9 → 3 | 已有凸一阶最优性与两条通用对偶值接口构成共享核心：先凸Lagrangian驻点给极小点，总互补罚项零给有限q，弱对偶给全局上界，再独立运输原inf/realdual/dual可行和最大点。九个来源入口对应三个核心接口，原完整陈述并不彼此等价；KKT本身没有可微性，812–815原可微与hg保持。 |
| [OPTLIB-0797](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Weak_Duality.lean#L52) `empty_domain_inf_value_top`<br>[OPTLIB-0798](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Weak_Duality.lean#L58) `empty_FeasSet_inf_value_top` | [`sInf_empty`](https://github.com/leanprover-community/mathlib4/blob/c5ea00351c28e24afc9f0f84379aa41082b1188f/Mathlib/Order/CompleteLattice/Basic.lean) | 2 → 1 | 空原域/可行集的inf与空域q分别由一般空集sInf/空集双iInf规范化，完整来源恢复，三个入口并不等价。 |
| [OPTLIB-0799](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Weak_Duality.lean#L62) `objective_le_sup`<br>[OPTLIB-0802](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Weak_Duality.lean#L84) `objective_infimum_global_minimum`<br>[OPTLIB-0804](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Weak_Duality.lean#L116) `objective_maximum_global_maximum` | [`EReal.coe_le_coe_iff`](https://github.com/leanprover-community/mathlib4/blob/c5ea00351c28e24afc9f0f84379aa41082b1188f/Mathlib/Data/EReal/Basic.lean)<br>[`le_sSup`](https://github.com/leanprover-community/mathlib4/blob/c5ea00351c28e24afc9f0f84379aa41082b1188f/Mathlib/Order/CompleteLattice/Defs.lean)<br>[`sInf_le`](https://github.com/leanprover-community/mathlib4/blob/c5ea00351c28e24afc9f0f84379aa41082b1188f/Mathlib/Order/CompleteLattice/Defs.lean) | 3 → 3 | 一般sInf/sSup成员界与EReal序嵌入组合恢复三个不同极值陈述；逐来源分别使用自己的接口子集，不把三来源三个序接口夸为优化定理压缩。 |
| [OPTLIB-0808](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Weak_Duality.lean#L188) `ConcaveOn.sum`<br>[OPTLIB-0809](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Weak_Duality.lean#L202) `convex_problem_convex_Lagrange` | [`ConcaveOn.finset_sum`](../../ReasLib/Analysis/Convex/Function.lean)<br>[`ConcaveOn.smul`](https://github.com/leanprover-community/mathlib4/blob/c5ea00351c28e24afc9f0f84379aa41082b1188f/Mathlib/Analysis/Convex/Function.lean)<br>[`ConvexOn.sub`](https://github.com/leanprover-community/mathlib4/blob/c5ea00351c28e24afc9f0f84379aa41082b1188f/Mathlib/Analysis/Convex/Function.lean) | 2 → 3 | 一般有限凹和被带非负乘子的约束Lagrangian凸性复用；808只使用finite-sum接口，809还需smul与ConvexOn.sub。两个来源三个接口如实标many-to-many，显式Convex d保留空和。 |
| [OPTLIB-0810](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Weak_Duality.lean#L221) `diff_problem_diff_Lagrange` | [`DifferentiableAt.const_mul`](https://github.com/leanprover-community/mathlib4/blob/c5ea00351c28e24afc9f0f84379aa41082b1188f/Mathlib/Analysis/Calculus/FDeriv/Mul.lean)<br>[`DifferentiableAt.fun_sum`](https://github.com/leanprover-community/mathlib4/blob/c5ea00351c28e24afc9f0f84379aa41082b1188f/Mathlib/Analysis/Calculus/FDeriv/Add.lean)<br>[`DifferentiableAt.sub`](https://github.com/leanprover-community/mathlib4/blob/c5ea00351c28e24afc9f0f84379aa41082b1188f/Mathlib/Analysis/Calculus/FDeriv/Add.lean) | 1 → 3 | 有限线性组合点可微的canonical闭包，原Complete明确omit，无全局可微或完备性增加。 |

## 来源证明资源（不计公共接口归并）

完整已恢复结论 471 = 公共映射来源 463 + 来源证明资源 8。
来源层具名恢复证书 8 个；Lean private 内核常量 0 个。这些资源未计入公共接口图、公共helper或压缩率。

| 来源 | 完整恢复证书 | 用途 |
| --- | --- | --- |
| [OPTLIB-0770](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Constrained_Problem.lean#L865) | [`OptlibRecovery.Constrained.eq_lemma`](tests/ConstrainedSourceResources.lean) | 770/772一次性范数辅助和773弱合同渐近反演保留为来源层具名恢复证书；不是Lean private常量，不计公共主接口、helper或压缩。773只用沿d的归一化余项极限，不添加Rz可微/连续、LICQ或m≤n。 |
| [OPTLIB-0772](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Constrained_Problem.lean#L899) | [`OptlibRecovery.Constrained.comap2`](tests/ConstrainedSourceResources.lean) | 770/772一次性范数辅助和773弱合同渐近反演保留为来源层具名恢复证书；不是Lean private常量，不计公共主接口、helper或压缩。773只用沿d的归一化余项极限，不添加Rz可微/连续、LICQ或m≤n。 |
| [OPTLIB-0773](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Optimality/Constrained_Problem.lean#L934) | [`OptlibRecovery.Constrained.LICQ_tendsto`](tests/ConstrainedSourceResources.lean) | 770/772一次性范数辅助和773弱合同渐近反演保留为来源层具名恢复证书；不是Lean private常量，不计公共主接口、helper或压缩。773只用沿d的归一化余项极限，不添加Rz可微/连续、LICQ或m≤n。 |
| [OPTLIB-0011](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L65) | [`OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.Satisfaction_ofthekkt`](tests/ADMMFoundationRecovery.lean) | 指定KKT见证的h字段投影，具名来源恢复资源，不计公共数学归并。 |
| [OPTLIB-0038](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L419) | [`OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.ADMM_iter_process₁'_eq2_1'`](tests/ADMMFoundationRecovery.lean) | 来源增广Lagrangian展开与点值/函数加法定义重排两具名来源证书；不计数学压缩。 |
| [OPTLIB-0039](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L426) | [`OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.ADMM_iter_process₁'_eq2_1'_1`](tests/ADMMFoundationRecovery.lean) | 来源增广Lagrangian展开与点值/函数加法定义重排两具名来源证书；不计数学压缩。 |
| [OPTLIB-0041](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L455) | [`OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.ADMM_iter_process₁'_eq2_2`](tests/ADMMFoundationRecovery.lean) | 逐项代换三个已计算次梯度和add_zero正规化，两具名来源证书；不伪装新公共结论。 |
| [OPTLIB-0042](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/Optlib/Algorithm/ADMM/Lemma.lean#L463) | [`OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.ADMM_iter_process₁'_eq2_3`](tests/ADMMFoundationRecovery.lean) | 逐项代换三个已计算次梯度和add_zero正规化，两具名来源证书；不伪装新公共结论。 |

## 合库意义与保真依据

### CALC-ADD

32 条来源结论对应 32 条公共接口，数量没有压缩。直接沿用 mathlib 的梯度定义、连续线性导数及 Riesz 映射运算，将加法、有限和、负号、差和常数平移接入同一套梯度 API。Filter、WithinAt、At 和梯度值公式保留各自实际用途；不为了数字好看将它们当成 1 条定理。

32 条来源陈述均有目标版本恢复证明。常数平移、负号相关梯度恒等式保留来源原有的弱假设，不额外加入可微性条件；一般 RCLike 适用范围保留。8 个使用检查和既有教材消费者回归提供复用证据。完整合同独立复核已通过。

实现提交：`e4b874b5ca1437a6b601a8b335c8070f775257f0`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[CALCULATION_ADD_PROGRESS.zh-CN.md](docs/batches/CALCULATION_ADD_PROGRESS.zh-CN.md)、[PROGRESS_2026-10-21.zh-CN.md](docs/batches/PROGRESS_2026-10-21.zh-CN.md)、[calculation-add-validation-2026-10-21.json](docs/batches/calculation-add-validation-2026-10-21.json)、[calculation-add-validation.json](docs/batches/calculation-add-validation.json)、[lemmas-validation.json](docs/batches/lemmas-validation.json)

### CALC-SMUL

20 条来源结论归并为 10 条公共定理，10 组二合一，减少 10 个重复入口（本批 50%）。原库已有 RCLike 泛型版本及带撇实数版本；本次保留泛型接口，实数陈述仅在恢复层特化。不是新发明复数推广，也不是将 20 条数学事实删除一半。

核心是带共轭的常数倍梯度规则：∇(c • f) = conj(c) • ∇f；在实数上共轭消去，左右乘常数由同一规则导出。10 条公共定理仍分别计数，即使共享一个 Filter 层核心证明也不能说只剩 1 条。20 条来源逐项恢复已编译，7 个使用检查包含实数特化与复数 I 的负号。完整合同独立复核已通过。

实现提交：`df22f128c873dff5a336a733635ddac43243a72c`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[PROGRESS_2026-10-21.zh-CN.md](docs/batches/PROGRESS_2026-10-21.zh-CN.md)、[calculation-smul-validation.json](docs/batches/calculation-smul-validation.json)、[lemmas-validation.json](docs/batches/lemmas-validation.json)

### CALC-BRIDGES

三条来源对偶表示引理复用两条现有一般代数定律（map_add 与半线性逆标量运输），新增公共定理为 0。第一条需要两条定律组合，另两条使用同一条运输定律，因此记为一个 3 来源/2 既有目标的多对多组件，不冒称三条原式等价于两条一般定理。

三个原始 helper 的完整头与局部变量保留在恢复文件中，各自经内核检查。目标模块直接使用既有表示定律，不导入恢复层；没有新增辅助 axiom、平行梯度定义或公开 equiv_lemma_* 名字。

实现提交：`0373bf4ec14ef9470b00615fb48d7beef58e8932`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[calculation-completion-validation.json](docs/batches/calculation-completion-validation.json)、[lemmas-validation.json](docs/batches/lemmas-validation.json)

### CALC-MUL

六条来源乘积结论对应三条新增泛型定理和一条既有实数 gradient_mul。HasGradientAt、HasGradientWithinAt 各合并一组实数特化；值公式保留泛型 gradient_fun_mul，并优先复用 main 既有实数接口及其求和顺序。新增名字不覆盖既有定义。

保留 RCLike 一般性、函数值共轭及原可微性假设；六个原式逐项恢复。复数 z² 在 i 处的梯度为 -2i 的使用检查已通过；实数新旧公式的兼容性及既有教材消费者通过回归。

实现提交：`0373bf4ec14ef9470b00615fb48d7beef58e8932`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[calculation-completion-validation.json](docs/batches/calculation-completion-validation.json)、[lemmas-validation.json](docs/batches/lemmas-validation.json)

### CALC-COMP

六条来源链式结论由五条公共定理恢复。原 comp_of_mem 的真实前提是 Tendsto，不是 membership；它由 HasGradientAtFilter.comp 特化恢复，不另造误导命名的公共 wrapper。其余 set/at 接口保留独立用途。

用 hL.prodMap 与 pure 映射匹配目标新版两点 filter 的非 deprecated API。保持原 Tendsto/MapsTo/可微性前提；复数乘 i 两次的梯度为 -1，且复合梯度已直接用于现有 gradient_method 的更新公式。

实现提交：`0373bf4ec14ef9470b00615fb48d7beef58e8932`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[calculation-completion-validation.json](docs/batches/calculation-completion-validation.json)、[lemmas-validation.json](docs/batches/lemmas-validation.json)

### LMM-SEMICONTINUITY

Canonical epigraph closedness; original global lower bound is unused.

冻结原 section 上下文逐项恢复；完整版新旧类型无省略导出。34个累计使用示例含负系数、零位移、复数、向量陪域及BCD坐标运输，独立来源审查与技术检查分开记录。

实现提交：`9963ef97b1877833df91472a0edd67f338d23418`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[lemmas-validation.json](docs/batches/lemmas-validation.json)

### LMM-CONTINUITY

One metric closed-ball continuity iff; strict and positivity statements reuse existing canonical APIs.

冻结原 section 上下文逐项恢复；完整版新旧类型无省略导出。34个累计使用示例含负系数、零位移、复数、向量陪域及BCD坐标运输，独立来源审查与技术检查分开记录。

实现提交：`9963ef97b1877833df91472a0edd67f338d23418`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[lemmas-validation.json](docs/batches/lemmas-validation.json)

### LMM-FDERIV

One arbitrary-field/codomain remainder iff, plus existing pointwise segment chain rule.

冻结原 section 上下文逐项恢复；完整版新旧类型无省略导出。34个累计使用示例含负系数、零位移、复数、向量陪域及BCD坐标运输，独立来源审查与技术检查分开记录。

实现提交：`9963ef97b1877833df91472a0edd67f338d23418`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[lemmas-validation.json](docs/batches/lemmas-validation.json)

### LMM-GRADIENT-ESTIMATES

Transport the single derivative remainder iff through the Riesz pairing.

冻结原 section 上下文逐项恢复；完整版新旧类型无省略导出。34个累计使用示例含负系数、零位移、复数、向量陪域及BCD坐标运输，独立来源审查与技术检查分开记录。

实现提交：`9963ef97b1877833df91472a0edd67f338d23418`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[lemmas-validation.json](docs/batches/lemmas-validation.json)

### LMM-QUADRATIC

One translated scaled norm-square formula; reuse existing linear and subtraction interfaces.

冻结原 section 上下文逐项恢复；完整版新旧类型无省略导出。34个累计使用示例含负系数、零位移、复数、向量陪域及BCD坐标运输，独立来源审查与技术检查分开记录。

实现提交：`9963ef97b1877833df91472a0edd67f338d23418`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[lemmas-validation.json](docs/batches/lemmas-validation.json)

### LMM-GRADIENT-CONTINUITY

Transport continuity of the derivative to the gradient; retain local hypotheses.

冻结原 section 上下文逐项恢复；完整版新旧类型无省略导出。34个累计使用示例含负系数、零位移、复数、向量陪域及BCD坐标运输，独立来源审查与技术检查分开记录。

实现提交：`9963ef97b1877833df91472a0edd67f338d23418`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[lemmas-validation.json](docs/batches/lemmas-validation.json)

### LMM-MEANVALUE

One segment-local gradient mean value theorem; recover global, closed-ball and convex restrictions.

冻结原 section 上下文逐项恢复；完整版新旧类型无省略导出。34个累计使用示例含负系数、零位移、复数、向量陪域及BCD坐标运输，独立来源审查与技术检查分开记录。

实现提交：`9963ef97b1877833df91472a0edd67f338d23418`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[lemmas-validation.json](docs/batches/lemmas-validation.json)

### LMM-PROD-NORMS

Reuse canonical Lp projection/inclusion norms and triangle inequality; no L2-only duplicates.

冻结原 section 上下文逐项恢复；完整版新旧类型无省略导出。34个累计使用示例含负系数、零位移、复数、向量陪域及BCD坐标运输，独立来源审查与技术检查分开记录。

实现提交：`9963ef97b1877833df91472a0edd67f338d23418`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[lemmas-validation.json](docs/batches/lemmas-validation.json)

### CVX-AFFINE

Reuse affine path identity; source nonnegative coefficients are unnecessary for equality.

全部冻结原式分别恢复；源/目标无省略完整类型导出。新API不加完备性、有限维、内点、连续梯度或非零方向；6个使用检查涵盖纯代数支持、边界驻点最优性、严格凸导数单射和平移平方范数严格凸性。

实现提交：`0d248c385620c4b3b6e73f2752b5e82286310759`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[convex-function-validation.json](docs/batches/convex-function-validation.json)

### CVX-SUPPORT

Pure algebra support hyperplanes imply convexity; no differentiability, norm, completeness or inner product.

全部冻结原式分别恢复；源/目标无省略完整类型导出。新API不加完备性、有限维、内点、连续梯度或非零方向；6个使用检查涵盖纯代数支持、边界驻点最优性、严格凸导数单射和平移平方范数严格凸性。

实现提交：`0d248c385620c4b3b6e73f2752b5e82286310759`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[convex-function-validation.json](docs/batches/convex-function-validation.json)

### CVX-FIRST-ORDER

Pointwise derivative lower bound and global iff; preserve point-only derivative assumption for 0366/0370.

全部冻结原式分别恢复；源/目标无省略完整类型导出。新API不加完备性、有限维、内点、连续梯度或非零方向；6个使用检查涵盖纯代数支持、边界驻点最优性、严格凸导数单射和平移平方范数严格凸性。

实现提交：`0d248c385620c4b3b6e73f2752b5e82286310759`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[convex-function-validation.json](docs/batches/convex-function-validation.json)

### CVX-MONOTONE

Monotone derivative pairing iff convexity in a real normed space; Hilbert gradient sources transport via toDual.

全部冻结原式分别恢复；源/目标无省略完整类型导出。新API不加完备性、有限维、内点、连续梯度或非零方向；6个使用检查涵盖纯代数支持、边界驻点最优性、严格凸导数单射和平移平方范数严格凸性。

实现提交：`0d248c385620c4b3b6e73f2752b5e82286310759`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[convex-function-validation.json](docs/batches/convex-function-validation.json)

### CVX-STRICT

Strict derivative pairing iff strict convexity, reduced along injective affine paths; no finite dimension or completeness.

全部冻结原式分别恢复；源/目标无省略完整类型导出。新API不加完备性、有限维、内点、连续梯度或非零方向；6个使用检查涵盖纯代数支持、边界驻点最优性、严格凸导数单射和平移平方范数严格凸性。

实现提交：`0d248c385620c4b3b6e73f2752b5e82286310759`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[convex-function-validation.json](docs/batches/convex-function-validation.json)

### OPT-FERMAT

Reuse canonical Fermat; no global gradient continuity or global differentiability in public interfaces.

四条原theorem完整恢复；DescentDirection作为第五个定义来源另行恢复，保留原proof-indexed参数与精确body、rfl展开证据，不新增平行公共谓词。4个使用例覆盖单点梯度、约束子集、非凸局部Fermat及具体平方函数。

实现提交：`b6b4dbff1c364e2bb819c20185a3a01e97a651e0`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[optimality-validation.json](docs/batches/optimality-validation.json)

### OPT-CONVEX-STATIONARY

Convexity plus point differentiability characterizes unconstrained minima by canonical fderiv zero; point differentiability is essential.

四条原theorem完整恢复；DescentDirection作为第五个定义来源另行恢复，保留原proof-indexed参数与精确body、rfl展开证据，不新增平行公共谓词。4个使用例覆盖单点梯度、约束子集、非凸局部Fermat及具体平方函数。

实现提交：`b6b4dbff1c364e2bb819c20185a3a01e97a651e0`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[optimality-validation.json](docs/batches/optimality-validation.json)

### SMOOTH-DERIV-UPPER

Canonical fderiv quadratic upper bound on convex domains; includes L=0 and needs no completeness.

原10个完整陈述逐项恢复；U允许零常数，Q允许负实常数，M/V无需梯度/凸性/完备性。模型gap被来源0698与C共享使用；C/H仅全空间且保留正值与canonical梯度所需可微性。6个使用例含不完备空间、零/负常数、任意模型场在min处消失及梯度步非扩张性。

实现提交：`af6c74afa5527858e5b71040aa244d774699b498`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[lsmooth-validation.json](docs/batches/lsmooth-validation.json)

### SMOOTH-MAP-COCOERCIVE

General map cocoercivity implies Lipschitz on any subset; no derivative, convexity or completeness.

原10个完整陈述逐项恢复；U允许零常数，Q允许负实常数，M/V无需梯度/凸性/完备性。模型gap被来源0698与C共享使用；C/H仅全空间且保留正值与canonical梯度所需可微性。6个使用例含不完备空间、零/负常数、任意模型场在min处消失及梯度步非扩张性。

实现提交：`af6c74afa5527858e5b71040aa244d774699b498`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[lsmooth-validation.json](docs/batches/lsmooth-validation.json)

### SMOOTH-UPPER-MODEL-GAP

Global upper model and global minimum imply norm/value gap bound, without gradient, differentiability, convexity or completeness.

原10个完整陈述逐项恢复；U允许零常数，Q允许负实常数，M/V无需梯度/凸性/完备性。模型gap被来源0698与C共享使用；C/H仅全空间且保留正值与canonical梯度所需可微性。6个使用例含不完备空间、零/负常数、任意模型场在min处消失及梯度步非扩张性。

实现提交：`af6c74afa5527858e5b71040aa244d774699b498`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[lsmooth-validation.json](docs/batches/lsmooth-validation.json)

### SMOOTH-QUADRATIC-MODEL

Quadratic shift convexity iff first-order upper model; arbitrary real L and convex domain, no completeness.

原10个完整陈述逐项恢复；U允许零常数，Q允许负实常数，M/V无需梯度/凸性/完备性。模型gap被来源0698与C共享使用；C/H仅全空间且保留正值与canonical梯度所需可微性。6个使用例含不完备空间、零/负常数、任意模型场在min处消失及梯度步非扩张性。

实现提交：`af6c74afa5527858e5b71040aa244d774699b498`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[lsmooth-validation.json](docs/batches/lsmooth-validation.json)

### SMOOTH-COCOERCIVITY

Global convex differentiable functions: quadratic shift and smoothness characterized by gradient cocoercivity; preserve univ and strict positive constants; C precedes H.

原10个完整陈述逐项恢复；U允许零常数，Q允许负实常数，M/V无需梯度/凸性/完备性。模型gap被来源0698与C共享使用；C/H仅全空间且保留正值与canonical梯度所需可微性。6个使用例含不完备空间、零/负常数、任意模型场在min处消失及梯度步非扩张性。

实现提交：`af6c74afa5527858e5b71040aa244d774699b498`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[lsmooth-validation.json](docs/batches/lsmooth-validation.json)

### SEQ-AVERAGE

三个旧 helper 有共同核心，可多对一复用，不需逐条保留重复公共名字。 Canonical review complete: preserve main finite-dimensional orbit API, general Hilbert D/P/R use explicit trajectory. Source classes transport through equivalences to explicit canonical data only in test layer.

7个原引理逐项恢复；原序列n+1/n+2索引分别检查。D无需凸性、a可任意实；P允许零步长；R用显式轨道与任意比较点，不加最优性。九字段类及匿名instance独立运输，不计公共定理数量。

实现提交：`3bddc34a1ccb3725de7ffa19beb6375e71acb53e`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[gd-validation.json](docs/batches/gd-validation.json)

### CONVEX-FIRST-ORDER

凸性结果应独立于算法轨道。 Canonical review complete: preserve main finite-dimensional orbit API, general Hilbert D/P/R use explicit trajectory. Source classes transport through equivalences to explicit canonical data only in test layer.

7个原引理逐项恢复；原序列n+1/n+2索引分别检查。D无需凸性、a可任意实；P允许零步长；R用显式轨道与任意比较点，不加最优性。九字段类及匿名instance独立运输，不计公共定理数量。

实现提交：`3bddc34a1ccb3725de7ffa19beb6375e71acb53e`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[gd-validation.json](docs/batches/gd-validation.json)

### GD-DESCENT

原 convex_lipschitz 实际没有 ConvexOn 假设，不能被名字误导。 Canonical review complete: preserve main finite-dimensional orbit API, general Hilbert D/P/R use explicit trajectory. Source classes transport through equivalences to explicit canonical data only in test layer.

7个原引理逐项恢复；原序列n+1/n+2索引分别检查。D无需凸性、a可任意实；P允许零步长；R用显式轨道与任意比较点，不加最优性。九字段类及匿名instance独立运输，不计公共定理数量。

实现提交：`3bddc34a1ccb3725de7ffa19beb6375e71acb53e`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[gd-validation.json](docs/batches/gd-validation.json)

### GD-POTENTIAL

原 point_descent_for_convex 的证明内部已有点级估计，可从轨道包装中提取。 Canonical review complete: preserve main finite-dimensional orbit API, general Hilbert D/P/R use explicit trajectory. Source classes transport through equivalences to explicit canonical data only in test layer.

7个原引理逐项恢复；原序列n+1/n+2索引分别检查。D无需凸性、a可任意实；P允许零步长；R用显式轨道与任意比较点，不加最优性。九字段类及匿名instance独立运输，不计公共定理数量。

实现提交：`3bddc34a1ccb3725de7ffa19beb6375e71acb53e`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[gd-validation.json](docs/batches/gd-validation.json)

### GD-RATE

最终算法结论只组合已经验证的核心与一般估计。 Canonical review complete: preserve main finite-dimensional orbit API, general Hilbert D/P/R use explicit trajectory. Source classes transport through equivalences to explicit canonical data only in test layer.

7个原引理逐项恢复；原序列n+1/n+2索引分别检查。D无需凸性、a可任意实；P允许零步长；R用显式轨道与任意比较点，不加最优性。九字段类及匿名instance独立运输，不计公共定理数量。

实现提交：`3bddc34a1ccb3725de7ffa19beb6375e71acb53e`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[gd-validation.json](docs/batches/gd-validation.json)

### SC-DEFINITION

Reuse the existing definition by introduction/elimination; explicitly count this owner as a definition, not a new or reused theorem.

8个原陈述逐项恢复。0488保留正m和两个点在域内；其余m允许任意实数；中心二次扰动推广凸域/系数/中心，点支撑仅需当前点导数，全部新core无CompleteSpace。六个使用例含负参数、零参数及prox唯一性组合。

实现提交：`2cb6d4e8d1ba44bc10c48c672668bb35a0672f61`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[strong-validation.json](docs/batches/strong-validation.json)

### SC-UNIQUE

Positive strong convexity implies strict convexity; reuse existing uniqueness without derivative or completeness.

8个原陈述逐项恢复。0488保留正m和两个点在域内；其余m允许任意实数；中心二次扰动推广凸域/系数/中心，点支撑仅需当前点导数，全部新core无CompleteSpace。六个使用例含负参数、零参数及prox唯一性组合。

实现提交：`2cb6d4e8d1ba44bc10c48c672668bb35a0672f61`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[strong-validation.json](docs/batches/strong-validation.json)

### SC-CENTERED

Centered quadratic perturbation over any convex domain, any real parameter, no completeness; needed by proximal uniqueness.

8个原陈述逐项恢复。0488保留正m和两个点在域内；其余m允许任意实数；中心二次扰动推广凸域/系数/中心，点支撑仅需当前点导数，全部新core无CompleteSpace。六个使用例含负参数、零参数及prox唯一性组合。

实现提交：`2cb6d4e8d1ba44bc10c48c672668bb35a0672f61`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[strong-validation.json](docs/batches/strong-validation.json)

### SC-MONOTONE

Three source directions/iff share one derivative-field iff, arbitrary real m and no completeness.

8个原陈述逐项恢复。0488保留正m和两个点在域内；其余m允许任意实数；中心二次扰动推广凸域/系数/中心，点支撑仅需当前点导数，全部新core无CompleteSpace。六个使用例含负参数、零参数及prox唯一性组合。

实现提交：`2cb6d4e8d1ba44bc10c48c672668bb35a0672f61`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[strong-validation.json](docs/batches/strong-validation.json)

### SC-FIRST-ORDER

Strong support from differentiability at a single point; no global field, completeness, or positive parameter.

8个原陈述逐项恢复。0488保留正m和两个点在域内；其余m允许任意实数；中心二次扰动推广凸域/系数/中心，点支撑仅需当前点导数，全部新core无CompleteSpace。六个使用例含负参数、零参数及prox唯一性组合。

实现提交：`2cb6d4e8d1ba44bc10c48c672668bb35a0672f61`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[strong-validation.json](docs/batches/strong-validation.json)

### GDS-PAIR

Joint strong-convex smooth pairing; preserve both L-m branches, no m≤L assumption.

3原合同逐项恢复。保留m,L正性，不增加m≤L；L-m两支保留。双点收缩无需极小点/轨道，R取显式更新与驻点，原最小点由Fermat运输；a=0/k=0/q=0与零维m>L实际测试。公开C作为额外helper完整计数。

实现提交：`d68ccbe96849b17c2bc6a3027538934ea3694210`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[gdstrong-validation.json](docs/batches/gdstrong-validation.json)

### GDS-FERMAT

Reuse canonical point Fermat; original global gradient/smooth/positive L are excess source assumptions.

3原合同逐项恢复。保留m,L正性，不增加m≤L；L-m两支保留。双点收缩无需极小点/轨道，R取显式更新与驻点，原最小点由Fermat运输；a=0/k=0/q=0与零维m>L实际测试。公开C作为额外helper完整计数。

实现提交：`d68ccbe96849b17c2bc6a3027538934ea3694210`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[gdstrong-validation.json](docs/batches/gdstrong-validation.json)

### GDS-RATE

Explicit trajectory geometric rate to stationary point, a≥0 allows zero; use mathlib le_geom, keep coefficient nonnegativity private.

3原合同逐项恢复。保留m,L正性，不增加m≤L；L-m两支保留。双点收缩无需极小点/轨道，R取显式更新与驻点，原最小点由Fermat运输；a=0/k=0/q=0与零维m>L实际测试。公开C作为额外helper完整计数。

实现提交：`d68ccbe96849b17c2bc6a3027538934ea3694210`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[gdstrong-validation.json](docs/batches/gdstrong-validation.json)

### BANACH-EPI-INTERIOR

Epigraph interior from continuity at one point, on arbitrary topological spaces.

4原theorem/lemma与5原定义分开恢复。Seminormed范围保留，无Complete/有限维；内点连续性弱化为点连续。within基点可在域外，空域支持集univ。新全域桥与现有Normed/EReal接口相等，旧文件不改。HB泛函保持连续，闭包取代长序列。新增公共membership/univ两helper与1个新定义分别计成本。

实现提交：`afd503747fd86092afd377643e2a3c491c0cc765`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[banach-validation.json](docs/batches/banach-validation.json)

### BANACH-EPI-FRONTIER

Graph frontier over every domain point, with no continuity or norm assumption.

4原theorem/lemma与5原定义分开恢复。Seminormed范围保留，无Complete/有限维；内点连续性弱化为点连续。within基点可在域外，空域支持集univ。新全域桥与现有Normed/EReal接口相等，旧文件不改。HB泛函保持连续，闭包取代长序列。新增公共membership/univ两helper与1个新定义分别计成本。

实现提交：`afd503747fd86092afd377643e2a3c491c0cc765`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[banach-validation.json](docs/batches/banach-validation.json)

### BANACH-EPI-OPEN

Reuse isOpen_lt applied to f∘fst and snd; no new strict-epigraph wrapper.

4原theorem/lemma与5原定义分开恢复。Seminormed范围保留，无Complete/有限维；内点连续性弱化为点连续。within基点可在域外，空域支持集univ。新全域桥与现有Normed/EReal接口相等，旧文件不改。HB泛函保持连续，闭包取代长序列。新增公共membership/univ两helper与1个新定义分别计成本。

实现提交：`afd503747fd86092afd377643e2a3c491c0cc765`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[banach-validation.json](docs/batches/banach-validation.json)

### BANACH-EXISTENCE

Convex continuous support at interior point using only point continuity; continuous HB separation and closure(interior epi)=closure epi replace dual descent/reconstruction and long sequence proofs.

4原theorem/lemma与5原定义分开恢复。Seminormed范围保留，无Complete/有限维；内点连续性弱化为点连续。within基点可在域外，空域支持集univ。新全域桥与现有Normed/EReal接口相等，旧文件不改。HB泛函保持连续，闭包取代长序列。新增公共membership/univ两helper与1个新定义分别计成本。

实现提交：`afd503747fd86092afd377643e2a3c491c0cc765`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[banach-validation.json](docs/batches/banach-validation.json)

### SG-DEFINITION-MEM

Two raw membership/definition identities reuse the existing Euclidean definition owner, separately from mathematical theorem consolidation.

保留全部原声明和逆Riesz方向的Complete假设。公共正向Riesz及零支持最优性不需要Complete；零支持不需凸性/连续性/基点在域内。全域和within经统一连续对偶支持接口恢复。0498/0526只计定义复用。

实现提交：`5b2f6c0bf6b71733d74cac324576b9b2f85ae0bf`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[subgradient-view-validation.json](docs/batches/subgradient-view-validation.json)

### SG-VECTOR-UNIV

Predicate univ iff and set univ equality share a single vector set equality.

保留全部原声明和逆Riesz方向的Complete假设。公共正向Riesz及零支持最优性不需要Complete；零支持不需凸性/连续性/基点在域内。全域和within经统一连续对偶支持接口恢复。0498/0526只计定义复用。

实现提交：`5b2f6c0bf6b71733d74cac324576b9b2f85ae0bf`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[subgradient-view-validation.json](docs/batches/subgradient-view-validation.json)

### SG-RESTRICT

Domain antitonicity on continuous supports generalizes global-to-within restriction; public proof only uses support membership.

保留全部原声明和逆Riesz方向的Complete假设。公共正向Riesz及零支持最优性不需要Complete；零支持不需凸性/连续性/基点在域内。全域和within经统一连续对偶支持接口恢复。0498/0526只计定义复用。

实现提交：`5b2f6c0bf6b71733d74cac324576b9b2f85ae0bf`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[subgradient-view-validation.json](docs/batches/subgradient-view-validation.json)

### SG-GLOBAL-RIESZ

Reuse existing global Riesz membership bridge; source inverse retains CompleteSpace, no new inverse wrapper.

保留全部原声明和逆Riesz方向的Complete假设。公共正向Riesz及零支持最优性不需要Complete；零支持不需凸性/连续性/基点在域内。全域和within经统一连续对偶支持接口恢复。0498/0526只计定义复用。

实现提交：`5b2f6c0bf6b71733d74cac324576b9b2f85ae0bf`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[subgradient-view-validation.json](docs/batches/subgradient-view-validation.json)

### SG-WITHIN-RIESZ

One within preimage membership bridge covers forward and inverse source versions; forward core needs no CompleteSpace.

保留全部原声明和逆Riesz方向的Complete假设。公共正向Riesz及零支持最优性不需要Complete；零支持不需凸性/连续性/基点在域内。全域和within经统一连续对偶支持接口恢复。0498/0526只计定义复用。

实现提交：`5b2f6c0bf6b71733d74cac324576b9b2f85ae0bf`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[subgradient-view-validation.json](docs/batches/subgradient-view-validation.json)

### SG-ZERO-MIN

Seven source optimality directions/iffs share one continuous-dual zero support iff IsMinOn. No convexity, continuity, completeness or base membership.

保留全部原声明和逆Riesz方向的Complete假设。公共正向Riesz及零支持最优性不需要Complete；零支持不需凸性/连续性/基点在域内。全域和within经统一连续对偶支持接口恢复。0498/0526只计定义复用。

实现提交：`5b2f6c0bf6b71733d74cac324576b9b2f85ae0bf`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[subgradient-view-validation.json](docs/batches/subgradient-view-validation.json)

### SG-CONGR

Function agreement on the support domain and at the base point gives one continuous-dual congruence, covering four source restrictions.

全域闭性/凸性复用既有EReal强对偶owner，经连续/线性Riesz原像恢复。within闭性为闭半空间交，凸性为支持不等式凸组合，均不需f正则。单调性保留双方基点在共同域内；原全域向量版是特化。singleton以一阶条件与Fermat证明，无Complete；向量原恢复完整保留Complete。0515/0516 Set.Nonempty和subtype Nonempty分别恢复，点连续弱化合法。无新增helper或定义。

实现提交：`03792bd32fa9d9f15262c90caa2ffe202c577b78`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[subgradient-properties-validation.json](docs/batches/subgradient-properties-validation.json)

### SG-CLOSED-GLOBAL

Reuse existing global EReal/continuous-dual closedness via continuous Riesz preimage.

全域闭性/凸性复用既有EReal强对偶owner，经连续/线性Riesz原像恢复。within闭性为闭半空间交，凸性为支持不等式凸组合，均不需f正则。单调性保留双方基点在共同域内；原全域向量版是特化。singleton以一阶条件与Fermat证明，无Complete；向量原恢复完整保留Complete。0515/0516 Set.Nonempty和subtype Nonempty分别恢复，点连续弱化合法。无新增helper或定义。

实现提交：`03792bd32fa9d9f15262c90caa2ffe202c577b78`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[subgradient-properties-validation.json](docs/batches/subgradient-properties-validation.json)

### SG-CLOSED-WITHIN

Within support is an intersection of closed halfspaces, with no sequence argument or regularity of f.

全域闭性/凸性复用既有EReal强对偶owner，经连续/线性Riesz原像恢复。within闭性为闭半空间交，凸性为支持不等式凸组合，均不需f正则。单调性保留双方基点在共同域内；原全域向量版是特化。singleton以一阶条件与Fermat证明，无Complete；向量原恢复完整保留Complete。0515/0516 Set.Nonempty和subtype Nonempty分别恢复，点连续弱化合法。无新增helper或定义。

实现提交：`03792bd32fa9d9f15262c90caa2ffe202c577b78`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[subgradient-properties-validation.json](docs/batches/subgradient-properties-validation.json)

### SG-CONVEX-GLOBAL

Reuse existing global support convexity via linear Riesz preimage.

全域闭性/凸性复用既有EReal强对偶owner，经连续/线性Riesz原像恢复。within闭性为闭半空间交，凸性为支持不等式凸组合，均不需f正则。单调性保留双方基点在共同域内；原全域向量版是特化。singleton以一阶条件与Fermat证明，无Complete；向量原恢复完整保留Complete。0515/0516 Set.Nonempty和subtype Nonempty分别恢复，点连续弱化合法。无新增helper或定义。

实现提交：`03792bd32fa9d9f15262c90caa2ffe202c577b78`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[subgradient-properties-validation.json](docs/batches/subgradient-properties-validation.json)

### SG-CONVEX-WITHIN

Within support convexity uses only weighted inequalities, without convexity of f or base membership.

全域闭性/凸性复用既有EReal强对偶owner，经连续/线性Riesz原像恢复。within闭性为闭半空间交，凸性为支持不等式凸组合，均不需f正则。单调性保留双方基点在共同域内；原全域向量版是特化。singleton以一阶条件与Fermat证明，无Complete；向量原恢复完整保留Complete。0515/0516 Set.Nonempty和subtype Nonempty分别恢复，点连续弱化合法。无新增helper或定义。

实现提交：`03792bd32fa9d9f15262c90caa2ffe202c577b78`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[subgradient-properties-validation.json](docs/batches/subgradient-properties-validation.json)

### SG-MONOTONE

Two supporting functionals yield a monotone pairing on a shared domain; global vector source is a specialization.

全域闭性/凸性复用既有EReal强对偶owner，经连续/线性Riesz原像恢复。within闭性为闭半空间交，凸性为支持不等式凸组合，均不需f正则。单调性保留双方基点在共同域内；原全域向量版是特化。singleton以一阶条件与Fermat证明，无Complete；向量原恢复完整保留Complete。0515/0516 Set.Nonempty和subtype Nonempty分别恢复，点连续弱化合法。无新增helper或定义。

实现提交：`03792bd32fa9d9f15262c90caa2ffe202c577b78`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[subgradient-properties-validation.json](docs/batches/subgradient-properties-validation.json)

### SG-NONEMPTY

Transport existing continuous-dual support existence via Riesz surjectivity; only point continuity at an interior point, preserving Set.Nonempty versus subtype Nonempty.

全域闭性/凸性复用既有EReal强对偶owner，经连续/线性Riesz原像恢复。within闭性为闭半空间交，凸性为支持不等式凸组合，均不需f正则。单调性保留双方基点在共同域内；原全域向量版是特化。singleton以一阶条件与Fermat证明，无Complete；向量原恢复完整保留Complete。0515/0516 Set.Nonempty和subtype Nonempty分别恢复，点连续弱化合法。无新增helper或定义。

实现提交：`03792bd32fa9d9f15262c90caa2ffe202c577b78`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[subgradient-properties-validation.json](docs/batches/subgradient-properties-validation.json)

### SG-SINGLETON

One continuous-dual singleton follows from first-order existence and Fermat applied to f minus support. No CompleteSpace needed in core; three original complete Hilbert results recovered.

全域闭性/凸性复用既有EReal强对偶owner，经连续/线性Riesz原像恢复。within闭性为闭半空间交，凸性为支持不等式凸组合，均不需f正则。单调性保留双方基点在共同域内；原全域向量版是特化。singleton以一阶条件与Fermat证明，无Complete；向量原恢复完整保留Complete。0515/0516 Set.Nonempty和subtype Nonempty分别恢复，点连续弱化合法。无新增helper或定义。

实现提交：`03792bd32fa9d9f15262c90caa2ffe202c577b78`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[subgradient-properties-validation.json](docs/batches/subgradient-properties-validation.json)

### SG-POS-SCALAR

One within continuous-dual positive scaling equality covers original predicate and vector set forms; c>0 essential for arbitrary domains.

严格正标量作用于任意域。加法包含与norm-zero复用既有owner；私有531复用mathlib顺序事实。sum先用已有代数分解，p1由f1点连续的独立squeeze helper变连续，p2=g-p1；无有限维/Complete/f2连续要求。来源向量逆Riesz完整保留原Complete。abs零点用norm球，非零用point singleton。helper显式另计，不以省名字隐藏成本。

实现提交：`83cd2d06bfb6031db966681afd11a2a8ca870df2`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[subgradient-computation-validation.json](docs/batches/subgradient-computation-validation.json)

### SG-ADD-SUBSET

Reuse existing algebraic/EReal inclusion via Riesz and real coercion; no new inclusion wrapper.

严格正标量作用于任意域。加法包含与norm-zero复用既有owner；私有531复用mathlib顺序事实。sum先用已有代数分解，p1由f1点连续的独立squeeze helper变连续，p2=g-p1；无有限维/Complete/f2连续要求。来源向量逆Riesz完整保留原Complete。abs零点用norm球，非零用point singleton。helper显式另计，不以省名字隐藏成本。

实现提交：`83cd2d06bfb6031db966681afd11a2a8ca870df2`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[subgradient-computation-validation.json](docs/batches/subgradient-computation-validation.json)

### SG-PRIVATE-LIMIT

Private original scalar limiting argument is an existing order fact; retain source recovery without new public lemma.

严格正标量作用于任意域。加法包含与norm-zero复用既有owner；私有531复用mathlib顺序事实。sum先用已有代数分解，p1由f1点连续的独立squeeze helper变连续，p2=g-p1；无有限维/Complete/f2连续要求。来源向量逆Riesz完整保留原Complete。abs零点用norm球，非零用point singleton。helper显式另计，不以省名字隐藏成本。

实现提交：`83cd2d06bfb6031db966681afd11a2a8ca870df2`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[subgradient-computation-validation.json](docs/batches/subgradient-computation-validation.json)

### SG-SUM-RULE

Reuse algebraic commonInterior decomposition and prove its first component continuous from point-continuity; second is g minus first. General normed core without finite dimension or completeness.

严格正标量作用于任意域。加法包含与norm-zero复用既有owner；私有531复用mathlib顺序事实。sum先用已有代数分解，p1由f1点连续的独立squeeze helper变连续，p2=g-p1；无有限维/Complete/f2连续要求。来源向量逆Riesz完整保留原Complete。abs零点用norm球，非零用point singleton。helper显式另计，不以省名字隐藏成本。

实现提交：`83cd2d06bfb6031db966681afd11a2a8ca870df2`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[subgradient-computation-validation.json](docs/batches/subgradient-computation-validation.json)

### SG-NORM-ZERO

Reuse existing continuous-dual norm-zero closed ball through isometric Riesz map; no vector wrapper.

严格正标量作用于任意域。加法包含与norm-zero复用既有owner；私有531复用mathlib顺序事实。sum先用已有代数分解，p1由f1点连续的独立squeeze helper变连续，p2=g-p1；无有限维/Complete/f2连续要求。来源向量逆Riesz完整保留原Complete。abs零点用norm球，非零用point singleton。helper显式另计，不以省名字隐藏成本。

实现提交：`83cd2d06bfb6031db966681afd11a2a8ca870df2`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[subgradient-computation-validation.json](docs/batches/subgradient-computation-validation.json)

### SG-ABS

Zero-point interval follows existing norm-zero interface; nonzero singleton follows point derivative and existing singleton, preserving Real.sign.

严格正标量作用于任意域。加法包含与norm-zero复用既有owner；私有531复用mathlib顺序事实。sum先用已有代数分解，p1由f1点连续的独立squeeze helper变连续，p2=g-p1；无有限维/Complete/f2连续要求。来源向量逆Riesz完整保留原Complete。abs零点用norm球，非零用point singleton。helper显式另计，不以省名字隐藏成本。

实现提交：`83cd2d06bfb6031db966681afd11a2a8ca870df2`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[subgradient-computation-validation.json](docs/batches/subgradient-computation-validation.json)

### MINIMA-COMPACT-SUBLEVEL

One compact nonempty sublevel gives nonempty and compact global minimizer set. Generalize source CompleteLinearOrder/DenselyOrdered/first-countable/order-topology assumptions to only a topology on E and LinearOrder F, so the same core genuinely applies to real proximal objectives.

只需一个非空紧子水平集。核心由现有lsc紧集极小值与闭子集紧性组合，删除CompleteLinearOrder/DenselyOrdered/F拓扑/FirstCountable依赖；原2完整合同保留所有原假设。原private0705及strictquasi0708/709仍pending。

实现提交：`cb717e926d41b9a9dd991ad577ba49284f307630`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[minima-compact-validation.json](docs/batches/minima-compact-validation.json)

### PROX-UNIQUE

Convex objective plus centered quadratic is strongly convex, then strict convexity gives uniqueness without CompleteSpace or ProperSpace. This publishing unit also records the batch-wide real-valued bridge helper used by source transports.

所有7原性质无Complete/Proper；0710/711实际仅NormedAddCommGroup。只新增实值/EReal运输helper，归属唯一性发布单元用于全批成本，不当作唯一性主定理。720显式拆为distance凸性与pow闭包，smul辅助组合；722保留负t；723保留正t；725通过prox_add_const去常数。原source9分别恢复，未新增平行prox定义或变换包装。

实现提交：`44760dbb4d2a68520163092eb2fc5dde081bbc51`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[prox-views-validation.json](docs/batches/prox-views-validation.json)

### PROX-QUADRATIC-CONVEX

Split the norm-square source into distance convexity and nonnegative power closure; nonnegative 1/2 scaling is an explicit proof dependency.

所有7原性质无Complete/Proper；0710/711实际仅NormedAddCommGroup。只新增实值/EReal运输helper，归属唯一性发布单元用于全批成本，不当作唯一性主定理。720显式拆为distance凸性与pow闭包，smul辅助组合；722保留负t；723保留正t；725通过prox_add_const去常数。原source9分别恢复，未新增平行prox定义或变换包装。

实现提交：`44760dbb4d2a68520163092eb2fc5dde081bbc51`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[prox-views-validation.json](docs/batches/prox-views-validation.json)

### PROX-SUBGRADIENT-UNIV

Reuse the already integrated univ vector equality; this source shares its primary owner with0499/0501.

所有7原性质无Complete/Proper；0710/711实际仅NormedAddCommGroup。只新增实值/EReal运输helper，归属唯一性发布单元用于全批成本，不当作唯一性主定理。720显式拆为distance凸性与pow闭包，smul辅助组合；722保留负t；723保留正t；725通过prox_add_const去常数。原source9分别恢复，未新增平行prox定义或变换包装。

实现提交：`44760dbb4d2a68520163092eb2fc5dde081bbc51`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[prox-views-validation.json](docs/batches/prox-views-validation.json)

### PROX-SCALING-TRANSLATION

Affine inverse-image equality recovers shift/dilation and scaled inverse dilation; retain t≠0 including negative dilation in0722.

所有7原性质无Complete/Proper；0710/711实际仅NormedAddCommGroup。只新增实值/EReal运输helper，归属唯一性发布单元用于全批成本，不当作唯一性主定理。720显式拆为distance凸性与pow闭包，smul辅助组合；722保留负t；723保留正t；725通过prox_add_const去常数。原source9分别恢复，未新增平行prox定义或变换包装。

实现提交：`44760dbb4d2a68520163092eb2fc5dde081bbc51`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[prox-views-validation.json](docs/batches/prox-views-validation.json)

### PROX-QUADRATIC-PERTURBATION

Linear and positive centered quadratic perturbations share the existing uncentered quadratic-linear formula; finite additive constant eliminated by existing prox_add_const.

所有7原性质无Complete/Proper；0710/711实际仅NormedAddCommGroup。只新增实值/EReal运输helper，归属唯一性发布单元用于全批成本，不当作唯一性主定理。720显式拆为distance凸性与pow闭包，smul辅助组合；722保留负t；723保留正t；725通过prox_add_const去常数。原source9分别恢复，未新增平行prox定义或变换包装。

实现提交：`44760dbb4d2a68520163092eb2fc5dde081bbc51`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[prox-views-validation.json](docs/batches/prox-views-validation.json)

### PROX-BOUNDED-EXISTENCE

One lsc bounded-below proximal nonempty/compact interface uses the compact-sublevel owner; no inner product or completeness required.

非凸lsc+bddBelow只需Normed+Proper，原恢复保留Inner+Complete+Proper；凸存在紧性复用既有singleton。一般KKT无Complete/Proper/目标函数连续性，二次项放sum首项。点导数替代全局梯度；728不除t保留t=0，729逆缩放仅ht>0。三个choice exact-body来源adapter和choose_spec另计数据，0新增公共定义。

实现提交：`70ffd207027ba9f7795134c98220f7b5196ca2b5`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[prox-final-validation.json](docs/batches/prox-final-validation.json)

### PROX-CONVEX-EXISTENCE

Existing proper closed convex singleton gives compactness/nonemptiness and existence for the real-valued continuous source.

非凸lsc+bddBelow只需Normed+Proper，原恢复保留Inner+Complete+Proper；凸存在紧性复用既有singleton。一般KKT无Complete/Proper/目标函数连续性，二次项放sum首项。点导数替代全局梯度；728不除t保留t=0，729逆缩放仅ht>0。三个choice exact-body来源adapter和choose_spec另计数据，0新增公共定义。

实现提交：`70ffd207027ba9f7795134c98220f7b5196ca2b5`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[prox-final-validation.json](docs/batches/prox-final-validation.json)

### PROX-DUAL-KKT

Continuous-dual KKT combines continuous quadratic-first sum, point singleton and zero optimality. NoComplete/Proper; positive scaling source recovered by support scaling.

非凸lsc+bddBelow只需Normed+Proper，原恢复保留Inner+Complete+Proper；凸存在紧性复用既有singleton。一般KKT无Complete/Proper/目标函数连续性，二次项放sum首项。点导数替代全局梯度；728不除t保留t=0，729逆缩放仅ht>0。三个choice exact-body来源adapter和choose_spec另计数据，0新增公共定义。

实现提交：`70ffd207027ba9f7795134c98220f7b5196ca2b5`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[prox-final-validation.json](docs/batches/prox-final-validation.json)

### PROX-DERIVATIVE-KKT

Point HasFDerivAt suffices for derivative equation; two global source gradient variants recover, nonnegative scaling never divides t so t=0 remains valid.

非凸lsc+bddBelow只需Normed+Proper，原恢复保留Inner+Complete+Proper；凸存在紧性复用既有singleton。一般KKT无Complete/Proper/目标函数连续性，二次项放sum首项。点导数替代全局梯度；728不除t保留t=0，729逆缩放仅ht>0。三个choice exact-body来源adapter和choose_spec另计数据，0新增公共定义。

实现提交：`70ffd207027ba9f7795134c98220f7b5196ca2b5`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[prox-final-validation.json](docs/batches/prox-final-validation.json)

### MINIMA-PRIVATE-INF

Original once-used infimum helper remains private; its coinitial sublevel principle reuses existing complete-order API, with subset comparison as proof dependency. No public l0 wrapper.

0705 source本来private，仍private恢复，通过既有coinitial infimum原理与subset比较证明，0新增公共声明，不声称定理压缩。严格拟凸按低于端点最大值定义，绝不替换成严格Jensen。definition无density，unique在dense ordered ring取0和1间权重，不加强为field或使用1/2；F仅线性序。原bundled LinearOrderedRing由target三类结构Ring/LinearOrder/IsStrictOrderedRing运输，Module及CompleteLinearOrder保留在来源层。

实现提交：`68b96e329b0015090d5d37d469cd9530a174ecec`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[minima-final-validation.json](docs/batches/minima-final-validation.json)

### MINIMA-STRICT-QUASI-UNIQUE

Minimum uniqueness from strict quasiconvexity and a weight between0 and1 in a dense ordered ring. No division/field/complete value order/module law in core.

0705 source本来private，仍private恢复，通过既有coinitial infimum原理与subset比较证明，0新增公共声明，不声称定理压缩。严格拟凸按低于端点最大值定义，绝不替换成严格Jensen。definition无density，unique在dense ordered ring取0和1间权重，不加强为field或使用1/2；F仅线性序。原bundled LinearOrderedRing由target三类结构Ring/LinearOrder/IsStrictOrderedRing运输，Module及CompleteLinearOrder保留在来源层。

实现提交：`68b96e329b0015090d5d37d469cd9530a174ecec`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[minima-final-validation.json](docs/batches/minima-final-validation.json)

### PG-RATE

Primary source rate from explicit orbit and arbitrary comparison point; no selector, source class, ProperSpace, h continuity or minimizer.

1原theorem分为公开一步potential helper及主rate，另原class数据不计theorem分母。显式prox轨道不依赖selector、Proper、h连续或极小点；potential保留残差，a≥0无需hstep；rate只a>0/La≤1且任意比较点，允许L0。原15字段class含h₃/minphi/hL/ori全部保留，h₁/h₂等价换为smooth+field_eq，双向逆与x/t/xm/L投影rfl。原PNat率保留Proper并覆盖k1，LASSO形状消费者系数恢复。

实现提交：`64c76aa83494d6e0cf2152073ac969d92d5d2e8b`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[pg-validation.json](docs/batches/pg-validation.json)

### NS-POTENTIAL

Arbitrarytheta between0and1, division-free affine updates include endpoints; positiveL forinverse step.

Original12-field class data4/Prop8 retained with exact inverse update3; no divisionfree conversion for arbitraryzero gamma. DataEquiv normalizes onlyregularity andgradientfield with4rflprojections. Step arbitrarytheta0through1 usingGDpotential/Jensen; rate arbitrarypositiveindexweights withmin andrecurrence, theta0unused; noinitialxassumption. SourcePNatcon usedonlyk>=2, firststepseparate.2originalprops ->2newprimarytheorems,0newhelper, notclaimednamecompression.

实现提交：`7a5b6938ceaeaf7e0c4cec08e07eee1a081d204d`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[ns-validation.json](docs/batches/ns-validation.json)

### NS-RATE

Positive-index generalweights, theta1=1 and coefficient recurrence; minimize comparison, no initialx condition.

Original12-field class data4/Prop8 retained with exact inverse update3; no divisionfree conversion for arbitraryzero gamma. DataEquiv normalizes onlyregularity andgradientfield with4rflprojections. Step arbitrarytheta0through1 usingGDpotential/Jensen; rate arbitrarypositiveindexweights withmin andrecurrence, theta0unused; noinitialxassumption. SourcePNatcon usedonlyk>=2, firststepseparate.2originalprops ->2newprimarytheorems,0newhelper, notclaimednamecompression.

实现提交：`7a5b6938ceaeaf7e0c4cec08e07eee1a081d204d`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[ns-validation.json](docs/batches/ns-validation.json)

### NAF-RATE

Explicitvariablepositive a/theta, theta0=1, recurrenceandmin; noLpositive/hcontinuous/Proper/selector.

Twooriginalrates shareoneprimary variable-step acceleratedprox interface, with2publichelpers explicitlycosted. Exactresidual step allowsa/theta0, rate allowsL0 butpositivesteps/weights. Weightedscalarowner atAlgebra.Order needsnooptimization orfield/commutativity/weightpositivity. Sourcegeneral18/fixed16fields andt/gammafunctions retained underseparate bidirectionaldataEquiv and10rflprojections; sourceinstanceone-way preserving5data by rfl. Firstzerostep viagamma0/oriy, sourceNatpred fromPNatupdates, k0rate andfixedcoefficientexact. OriginalsourcepositiveL retained despitecoreL0. NoacceptedNSownerchanged.

实现提交：`4ea21c7d21c85debd274f74a59840f6c6e9bf925`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[naf-validation.json](docs/batches/naf-validation.json)

### NAS-RATE

Positive-index variable a/theta, theta1=1, recurrenceandmin; noLpositive/hcontinuous/Proper/selector.

Twooriginalrates shareoneprimary auxiliaryprox/averaged-gradient variable-step rate with1newpublicpointhelper. CanonicaldualKKT/upperbound/firstordersupport/Jensen give exacttheta²residual; pointallowsa0, positiveweight; rateallowsL0. Reuses acceptedweighted_potential_le_initial unchanged asactualsecondalgorithmconsumer; notcountedagainasnew. General20/fixed18fields6data retained via2Equiv12rfl andone-wayinstance6rfl. Original4.13sourceinstance6rflcert includingomittedz. Sourcegamma0half/gamma1one andall-nbounds retained, publicpositiveindicesonly; initialdirection/k0 exact.

实现提交：`b907665e4d87f205104a028f6e4031e40c5004d8`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[nas-validation.json](docs/batches/nas-validation.json)

### INV-KERNEL

Purecanonicalreuse:8originallemmas->6existingprimaryinterfaces, zero newpublic/helper. Kernel andinjectivity bridges sharecanonical adjoint result; A†A andA lowerbounds both recoveredfromfinite-domain injectiveiffantilipschitz, skippingunnecessarysurjectivity/openmapping/two-constant chain. Strictpositiveconstant andzero-dimensionalcase preserved. NoProxdependency inrecovery.

8originallemmas share6existingcanonicaltargets,0newpublic/helper. Preserve0001 noComplete and0002..8 bothCompleteX/Y includingoldproof-only0008. FiniteDim only0005/6/8. Kerneladjoint equality reversed faithfully;adjointinjectivity iff restoresbothkernelbotandinjectivity. Directfinite-domain injectiveiffantilipschitz onA†A orA givesstrictpositiveRealconstant, noNontrivial assumption, zeroHilbertbottomsubmodule smoke. Source0007usesstrictpositivebound notopNorm. ADMM twoerror normboundshapechecked, no claimfullADMMconsumercompiled.

实现提交：`9f0618e079c2a8999034d25a7719be52020201ba`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[inv-validation.json](docs/batches/inv-validation.json)

### INV-ADJOINT-KERNEL

Purecanonicalreuse:8originallemmas->6existingprimaryinterfaces, zero newpublic/helper. Kernel andinjectivity bridges sharecanonical adjoint result; A†A andA lowerbounds both recoveredfromfinite-domain injectiveiffantilipschitz, skippingunnecessarysurjectivity/openmapping/two-constant chain. Strictpositiveconstant andzero-dimensionalcase preserved. NoProxdependency inrecovery.

8originallemmas share6existingcanonicaltargets,0newpublic/helper. Preserve0001 noComplete and0002..8 bothCompleteX/Y includingoldproof-only0008. FiniteDim only0005/6/8. Kerneladjoint equality reversed faithfully;adjointinjectivity iff restoresbothkernelbotandinjectivity. Directfinite-domain injectiveiffantilipschitz onA†A orA givesstrictpositiveRealconstant, noNontrivial assumption, zeroHilbertbottomsubmodule smoke. Source0007usesstrictpositivebound notopNorm. ADMM twoerror normboundshapechecked, no claimfullADMMconsumercompiled.

实现提交：`9f0618e079c2a8999034d25a7719be52020201ba`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[inv-validation.json](docs/batches/inv-validation.json)

### INV-ADJOINT-INJECTIVE

Purecanonicalreuse:8originallemmas->6existingprimaryinterfaces, zero newpublic/helper. Kernel andinjectivity bridges sharecanonical adjoint result; A†A andA lowerbounds both recoveredfromfinite-domain injectiveiffantilipschitz, skippingunnecessarysurjectivity/openmapping/two-constant chain. Strictpositiveconstant andzero-dimensionalcase preserved. NoProxdependency inrecovery.

8originallemmas share6existingcanonicaltargets,0newpublic/helper. Preserve0001 noComplete and0002..8 bothCompleteX/Y includingoldproof-only0008. FiniteDim only0005/6/8. Kerneladjoint equality reversed faithfully;adjointinjectivity iff restoresbothkernelbotandinjectivity. Directfinite-domain injectiveiffantilipschitz onA†A orA givesstrictpositiveRealconstant, noNontrivial assumption, zeroHilbertbottomsubmodule smoke. Source0007usesstrictpositivebound notopNorm. ADMM twoerror normboundshapechecked, no claimfullADMMconsumercompiled.

实现提交：`9f0618e079c2a8999034d25a7719be52020201ba`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[inv-validation.json](docs/batches/inv-validation.json)

### INV-ADJOINT-SURJECTIVE

Purecanonicalreuse:8originallemmas->6existingprimaryinterfaces, zero newpublic/helper. Kernel andinjectivity bridges sharecanonical adjoint result; A†A andA lowerbounds both recoveredfromfinite-domain injectiveiffantilipschitz, skippingunnecessarysurjectivity/openmapping/two-constant chain. Strictpositiveconstant andzero-dimensionalcase preserved. NoProxdependency inrecovery.

8originallemmas share6existingcanonicaltargets,0newpublic/helper. Preserve0001 noComplete and0002..8 bothCompleteX/Y includingoldproof-only0008. FiniteDim only0005/6/8. Kerneladjoint equality reversed faithfully;adjointinjectivity iff restoresbothkernelbotandinjectivity. Directfinite-domain injectiveiffantilipschitz onA†A orA givesstrictpositiveRealconstant, noNontrivial assumption, zeroHilbertbottomsubmodule smoke. Source0007usesstrictpositivebound notopNorm. ADMM twoerror normboundshapechecked, no claimfullADMMconsumercompiled.

实现提交：`9f0618e079c2a8999034d25a7719be52020201ba`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[inv-validation.json](docs/batches/inv-validation.json)

### INV-LOWER-BOUND

Purecanonicalreuse:8originallemmas->6existingprimaryinterfaces, zero newpublic/helper. Kernel andinjectivity bridges sharecanonical adjoint result; A†A andA lowerbounds both recoveredfromfinite-domain injectiveiffantilipschitz, skippingunnecessarysurjectivity/openmapping/two-constant chain. Strictpositiveconstant andzero-dimensionalcase preserved. NoProxdependency inrecovery.

8originallemmas share6existingcanonicaltargets,0newpublic/helper. Preserve0001 noComplete and0002..8 bothCompleteX/Y includingoldproof-only0008. FiniteDim only0005/6/8. Kerneladjoint equality reversed faithfully;adjointinjectivity iff restoresbothkernelbotandinjectivity. Directfinite-domain injectiveiffantilipschitz onA†A orA givesstrictpositiveRealconstant, noNontrivial assumption, zeroHilbertbottomsubmodule smoke. Source0007usesstrictpositivebound notopNorm. ADMM twoerror normboundshapechecked, no claimfullADMMconsumercompiled.

实现提交：`9f0618e079c2a8999034d25a7719be52020201ba`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[inv-validation.json](docs/batches/inv-validation.json)

### INV-ADJOINT-BOUND

Purecanonicalreuse:8originallemmas->6existingprimaryinterfaces, zero newpublic/helper. Kernel andinjectivity bridges sharecanonical adjoint result; A†A andA lowerbounds both recoveredfromfinite-domain injectiveiffantilipschitz, skippingunnecessarysurjectivity/openmapping/two-constant chain. Strictpositiveconstant andzero-dimensionalcase preserved. NoProxdependency inrecovery.

8originallemmas share6existingcanonicaltargets,0newpublic/helper. Preserve0001 noComplete and0002..8 bothCompleteX/Y includingoldproof-only0008. FiniteDim only0005/6/8. Kerneladjoint equality reversed faithfully;adjointinjectivity iff restoresbothkernelbotandinjectivity. Directfinite-domain injectiveiffantilipschitz onA†A orA givesstrictpositiveRealconstant, noNontrivial assumption, zeroHilbertbottomsubmodule smoke. Source0007usesstrictpositivebound notopNorm. ADMM twoerror normboundshapechecked, no claimfullADMMconsumercompiled.

实现提交：`9f0618e079c2a8999034d25a7719be52020201ba`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[inv-validation.json](docs/batches/inv-validation.json)

### LASSO-DOT-MUL

六个原矩阵/内积/符号命题复用五个canonical接口；0308/0309为同一Euclidean内积的自配对和一般配对。零新增公开包装或helper。保留原PNat维数、矩形A、Euclidean L2范数和Real.sign；转换仅发生于来源恢复层，其他九个LASSO来源仍待处理。

保留六项实际完整原合同，0308/0309只有m，其他矩阵来源PNat双维矩形，0315仅实数。Euclidean L2不得混用裸Pi sup范数。root sign_mul_abs经私有Real.sign转换使用；实共轭转置桥。后续二次残差恒等式消费者已编译，完整梯度/算法收敛未在本批声称。

实现提交：`c6011f6008aee992593729d61ce688252d678b23`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[lasso-algebra-validation.json](docs/batches/lasso-algebra-validation.json)

### LASSO-MUL-SUB

六个原矩阵/内积/符号命题复用五个canonical接口；0308/0309为同一Euclidean内积的自配对和一般配对。零新增公开包装或helper。保留原PNat维数、矩形A、Euclidean L2范数和Real.sign；转换仅发生于来源恢复层，其他九个LASSO来源仍待处理。

保留六项实际完整原合同，0308/0309只有m，其他矩阵来源PNat双维矩形，0315仅实数。Euclidean L2不得混用裸Pi sup范数。root sign_mul_abs经私有Real.sign转换使用；实共轭转置桥。后续二次残差恒等式消费者已编译，完整梯度/算法收敛未在本批声称。

实现提交：`c6011f6008aee992593729d61ce688252d678b23`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[lasso-algebra-validation.json](docs/batches/lasso-algebra-validation.json)

### LASSO-INNER-DOT

六个原矩阵/内积/符号命题复用五个canonical接口；0308/0309为同一Euclidean内积的自配对和一般配对。零新增公开包装或helper。保留原PNat维数、矩形A、Euclidean L2范数和Real.sign；转换仅发生于来源恢复层，其他九个LASSO来源仍待处理。

保留六项实际完整原合同，0308/0309只有m，其他矩阵来源PNat双维矩形，0315仅实数。Euclidean L2不得混用裸Pi sup范数。root sign_mul_abs经私有Real.sign转换使用；实共轭转置桥。后续二次残差恒等式消费者已编译，完整梯度/算法收敛未在本批声称。

实现提交：`c6011f6008aee992593729d61ce688252d678b23`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[lasso-algebra-validation.json](docs/batches/lasso-algebra-validation.json)

### LASSO-SIGN

六个原矩阵/内积/符号命题复用五个canonical接口；0308/0309为同一Euclidean内积的自配对和一般配对。零新增公开包装或helper。保留原PNat维数、矩形A、Euclidean L2范数和Real.sign；转换仅发生于来源恢复层，其他九个LASSO来源仍待处理。

保留六项实际完整原合同，0308/0309只有m，其他矩阵来源PNat双维矩形，0315仅实数。Euclidean L2不得混用裸Pi sup范数。root sign_mul_abs经私有Real.sign转换使用；实共轭转置桥。后续二次残差恒等式消费者已编译，完整梯度/算法收敛未在本批声称。

实现提交：`c6011f6008aee992593729d61ce688252d678b23`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[lasso-algebra-validation.json](docs/batches/lasso-algebra-validation.json)

### LASSO-GRAM-ZERO

六个原矩阵/内积/符号命题复用五个canonical接口；0308/0309为同一Euclidean内积的自配对和一般配对。零新增公开包装或helper。保留原PNat维数、矩形A、Euclidean L2范数和Real.sign；转换仅发生于来源恢复层，其他九个LASSO来源仍待处理。

保留六项实际完整原合同，0308/0309只有m，其他矩阵来源PNat双维矩形，0315仅实数。Euclidean L2不得混用裸Pi sup范数。root sign_mul_abs经私有Real.sign转换使用；实共轭转置桥。后续二次残差恒等式消费者已编译，完整梯度/算法收敛未在本批声称。

实现提交：`c6011f6008aee992593729d61ce688252d678b23`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[lasso-algebra-validation.json](docs/batches/lasso-algebra-validation.json)

### LASSO-QUADRATIC-GRADIENT

0310/0312统一为一般实Hilbert空间CLM残差平方范数梯度：A任意含零，c任意含负，b任意，双方Complete为当前adjoint API所需；可供ADMM二次罚项直接复用。0311只服务来源的线性梯度通过既有CLM微分与adjoint/Riesz运输，不新增公开包装。0313不依赖梯度，直接距离凸性+非负平方/缩放+线性预合成。0314通过L2到L1的线性换范数及既有norm凸性，坐标和确为L1。五原合同逐项恢复，prox和算法尚未验收。

保留五原完整合同；0310原值为向量2倍，0311保持private和完整b参数。0312/13的仿射L2残差、0314仅n的L1范数。泛化梯度c任意含负/A含零，ADMM第一块二次残差已作为消费者检查。双方Complete仅publicadjointAPI要求，来源仍Euclidean自动实例。0313/14通过既有凸性，无新增公开包装。

实现提交：`fcc72b17d7500fc02ce5b5b5cb52e77ae2801956`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[lasso-analysis-validation.json](docs/batches/lasso-analysis-validation.json)

### LASSO-LINEAR-GRADIENT

0310/0312统一为一般实Hilbert空间CLM残差平方范数梯度：A任意含零，c任意含负，b任意，双方Complete为当前adjoint API所需；可供ADMM二次罚项直接复用。0311只服务来源的线性梯度通过既有CLM微分与adjoint/Riesz运输，不新增公开包装。0313不依赖梯度，直接距离凸性+非负平方/缩放+线性预合成。0314通过L2到L1的线性换范数及既有norm凸性，坐标和确为L1。五原合同逐项恢复，prox和算法尚未验收。

保留五原完整合同；0310原值为向量2倍，0311保持private和完整b参数。0312/13的仿射L2残差、0314仅n的L1范数。泛化梯度c任意含负/A含零，ADMM第一块二次残差已作为消费者检查。双方Complete仅publicadjointAPI要求，来源仍Euclidean自动实例。0313/14通过既有凸性，无新增公开包装。

实现提交：`fcc72b17d7500fc02ce5b5b5cb52e77ae2801956`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[lasso-analysis-validation.json](docs/batches/lasso-analysis-validation.json)

### LASSO-QUADRATIC-CONVEX

0310/0312统一为一般实Hilbert空间CLM残差平方范数梯度：A任意含零，c任意含负，b任意，双方Complete为当前adjoint API所需；可供ADMM二次罚项直接复用。0311只服务来源的线性梯度通过既有CLM微分与adjoint/Riesz运输，不新增公开包装。0313不依赖梯度，直接距离凸性+非负平方/缩放+线性预合成。0314通过L2到L1的线性换范数及既有norm凸性，坐标和确为L1。五原合同逐项恢复，prox和算法尚未验收。

保留五原完整合同；0310原值为向量2倍，0311保持private和完整b参数。0312/13的仿射L2残差、0314仅n的L1范数。泛化梯度c任意含负/A含零，ADMM第一块二次残差已作为消费者检查。双方Complete仅publicadjointAPI要求，来源仍Euclidean自动实例。0313/14通过既有凸性，无新增公开包装。

实现提交：`fcc72b17d7500fc02ce5b5b5cb52e77ae2801956`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[lasso-analysis-validation.json](docs/batches/lasso-analysis-validation.json)

### LASSO-L1-CONVEX

0310/0312统一为一般实Hilbert空间CLM残差平方范数梯度：A任意含零，c任意含负，b任意，双方Complete为当前adjoint API所需；可供ADMM二次罚项直接复用。0311只服务来源的线性梯度通过既有CLM微分与adjoint/Riesz运输，不新增公开包装。0313不依赖梯度，直接距离凸性+非负平方/缩放+线性预合成。0314通过L2到L1的线性换范数及既有norm凸性，坐标和确为L1。五原合同逐项恢复，prox和算法尚未验收。

保留五原完整合同；0310原值为向量2倍，0311保持private和完整b参数。0312/13的仿射L2残差、0314仅n的L1范数。泛化梯度c任意含负/A含零，ADMM第一块二次残差已作为消费者检查。双方Complete仅publicadjointAPI要求，来源仍Euclidean自动实例。0313/14通过既有凸性，无新增公开包装。

实现提交：`fcc72b17d7500fc02ce5b5b5cb52e77ae2801956`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[lasso-analysis-validation.json](docs/batches/lasso-analysis-validation.json)

### LASSO-COORDINATE-PROX

L1近端按坐标分离后复用既有scalar absolute-value soft-threshold公式。λ=tμ≥0仅为canonical所需，原来源t>0/μ>0完整保留。Real.sign与SignType.sign、max与posPart在私有来源桥统一；原PiLp2范数不变，不引入公开LASSO包装或重复KKT证明。

原t>0、μ>0、h=μΣnorm、PNat L2、x/xm及逐坐标Real.sign/max公式均完整保留。canonical仅需λ=tμ≥0，scalarproper自动由实值函数得到，无额外假设。实值到EReal有限和桥、坐标可分离及scalar阈值全部以固定内核证明。阈值零与±边界、空指标canonical及负阈值反例均检查。完整LASSO算法未冒称完成。

实现提交：`5cd152f7d52fe942bd279c24b79d0dd919fbd96d`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[lasso-prox-validation.json](docs/batches/lasso-prox-validation.json)

### LASSO-RATE

原17字段(8数据+9Prop，其中5定义等式)与7字段(3自由数据+4Prop)FixedData通过真Equiv双向恢复；不把字段减少当作定理压缩。原μpos/Aneq参数、GramCLM的NNReal范数、reciprocal step、同k y后新x顺序保留。PG直接传入原p.x/t/xm/L保持四投影rfl，原匿名实例显式p不改成[p]。最终率复用已验收公共PG接口，无新公开算法类/率/辅助定理。

原μpos、Aneq、17字段及NNReal GramCLM范数/reciprocal步长/PNat k完整保留。通过显式p的PG15字段传输，x/t/xm/L四投影rfl，直接复用已验收率。FixedData数据精简独立于theorem计数，不把五等式及五冗余data消去当10条结论压缩。

实现提交：`7bd5a2b7d7f27705d2a6ea8edccde90a9693e7cb`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[lasso-data-validation.json](docs/batches/lasso-data-validation.json)

### SGM-LIPSCHITZ

一般实赋范空间在各点有连续线性支撑且支撑范数有界时推出Lipschitz，无Complete/FiniteDim/inner/额外严格G>0。原Hilbert反向由Riesz满射运输；Lipschitz到范数界复用既有open-closure canonical，允许G=0且不需凸性/Complete。原iff拆成两个方向，三来源两目标构成多对多，不另造公开iff。

0336/38原Complete/hf/hc全保留，经Riesz逆映射将所有dual支持转成向量支持；0337无Complete/convex/continuity，Riesz正向isometry仅需inner。G=0可用；现有FiniteDim iff与strictpositive包装不能代替。0338分成两方向，因此3源2owner记多对多，不宣称机械压成2定理。

实现提交：`fd7f1048346a4befe710b84d7d73cf56e10b6842`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[sgm-lipschitz-validation.json](docs/batches/sgm-lipschitz-validation.json)

### SGM-FINITE

不要求class的非负步长点级势函数和有限加权下界估计；保留实际a²‖g‖²误差及终点负势函数，允许n=0/零步长/任意比较点，无Complete/convex/Lipschitz/min假设。原类9字段只留来源层。一般率/固定步长先用沿轨道normg≤G；固定距离先用a‖g‖=s保留误差再用hm非负gap，不能通过粗化一般率恢复。

三有限步率共用一个精确误差的加权下界估计，另1公开点级helper。0340/41任意比较点；0342保留hm与s>0，误差先替换成n*s²，之后用非负gap缩放权重。原341/342证明才用Complete仍显式保留；不把class字段当定理。

实现提交：`b235fbac55e7d27f92cc980eac2b75207f507f7d`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[sgm-finite-validation.json](docs/batches/sgm-finite-validation.json)

### SGM-CONVERGENCE

显式轨道best-value收敛：非负步长、选定支持及沿轨道范数界；只要求比较值≤各轨道值。a→0和Σa→∞经mathlib小量求和得到Σa²/Σa→0；无需Complete/convex/全局Lipschitz/严格逐步正/平方步长可和。与finite core共用精确误差势函数，不另造通用Cesaro求和helper。

原hm产生轨道下界；原Lipschitz界由已接受0337得到；严格正ha只用其非负性；n+1累计发散转range n再恢复原bestvalue索引，不添加Complete。1来源1公共接口，无伪定理压缩率。

实现提交：`705f4fed756bcd1ccc726297d5b107ec3d08fc57`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[sgm-convergence-validation.json](docs/batches/sgm-convergence-validation.json)

### CONIC-CARATHEODORY

原无限坐标quadrant/Ici0、coe/Subtype.val、有限非负系数cone/PointedCone.hull通过NNReal span表示统一，不新增平行公开定义。主定理推广任意索引及纯实模，保留最小基数和线性独立；原private删项来源由主接口恢复。空集生成零锥、重复索引、零向量和n=0均保持；公共证明内部删项助手保持private，避免来源恢复反向循环。

主定理同时保留独立性和最小基数。来源私有删项由最小独立τ≠s选s\τ并用hull_mono恢复，公共owner内部独立证明删项与极小化，不调用来源恢复；2源1主接口、内部private助手成本说明，不造公开erase副本。

实现提交：`b4cff20777a65124bf027c31104dc1482868b6de`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[conic-validation.json](docs/batches/conic-validation.json)

### CLOSED-BRIDGE

两个系数定义canonical为Ici0及PointedCone.hull(rangeV)；子类型/全索引表示、单调性、有限独立子锥分解复用已有接口。两闭性来源共享1条Hausdorff实TVS有限生成锥闭性；仅系数定义域有限维，环境不需Norm/Complete/FiniteDim，公共声明内classical，不加DecidableEq。独立子锥由既有linearMap闭嵌入证闭，再有限并；保留空独立子族和重复/零生成元。

来源完整陈述/索引/集合等式或闭性与原LI假设逐项恢复。Decomposition复用上一批new owner，不重复计新公开定理；closed两来源由一般闭性恢复，不额外加环境有限维。

实现提交：`46ab23885f7d855a0b88dc6c605b5dfa338f1a65`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[closed-cone-validation.json](docs/batches/closed-cone-validation.json)

### CLOSED-MONOTONE

两个系数定义canonical为Ici0及PointedCone.hull(rangeV)；子类型/全索引表示、单调性、有限独立子锥分解复用已有接口。两闭性来源共享1条Hausdorff实TVS有限生成锥闭性；仅系数定义域有限维，环境不需Norm/Complete/FiniteDim，公共声明内classical，不加DecidableEq。独立子锥由既有linearMap闭嵌入证闭，再有限并；保留空独立子族和重复/零生成元。

来源完整陈述/索引/集合等式或闭性与原LI假设逐项恢复。Decomposition复用上一批new owner，不重复计新公开定理；closed两来源由一般闭性恢复，不额外加环境有限维。

实现提交：`46ab23885f7d855a0b88dc6c605b5dfa338f1a65`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[closed-cone-validation.json](docs/batches/closed-cone-validation.json)

### CLOSED-DECOMPOSITION

两个系数定义canonical为Ici0及PointedCone.hull(rangeV)；子类型/全索引表示、单调性、有限独立子锥分解复用已有接口。两闭性来源共享1条Hausdorff实TVS有限生成锥闭性；仅系数定义域有限维，环境不需Norm/Complete/FiniteDim，公共声明内classical，不加DecidableEq。独立子锥由既有linearMap闭嵌入证闭，再有限并；保留空独立子族和重复/零生成元。

来源完整陈述/索引/集合等式或闭性与原LI假设逐项恢复。Decomposition复用上一批new owner，不重复计新公开定理；closed两来源由一般闭性恢复，不额外加环境有限维。

实现提交：`46ab23885f7d855a0b88dc6c605b5dfa338f1a65`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[closed-cone-validation.json](docs/batches/closed-cone-validation.json)

### CLOSED-FINITE

两个系数定义canonical为Ici0及PointedCone.hull(rangeV)；子类型/全索引表示、单调性、有限独立子锥分解复用已有接口。两闭性来源共享1条Hausdorff实TVS有限生成锥闭性；仅系数定义域有限维，环境不需Norm/Complete/FiniteDim，公共声明内classical，不加DecidableEq。独立子锥由既有linearMap闭嵌入证闭，再有限并；保留空独立子族和重复/零生成元。

来源完整陈述/索引/集合等式或闭性与原LI假设逐项恢复。Decomposition复用上一批new owner，不重复计新公开定理；closed两来源由一般闭性恢复，不额外加环境有限维。

实现提交：`46ab23885f7d855a0b88dc6c605b5dfa338f1a65`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[closed-cone-validation.json](docs/batches/closed-cone-validation.json)

### FARKAS-COEFF-BRIDGE

首11来源仅canonical系数表示、序极限、正负部分、有限和重索引和Nat平移编码辅助。十原private逐项保留完整来源合同与private可见性，不进入公共数学core；不把删除旧编码辅助冒充新增优化数学。0382/83共享极限序闭性、0389/90/91共享Finset不交集规范接口，均无新增公开声明。后续Farkas直接用FG与分离，不依赖这些Nat编码。

原完整来源type与private可见性逐项恢复；canonical为已有数学/组合接口，proof-only Nat编码未提升公共core，源私有辅助数量单列说明。

实现提交：`fc6e4f391259b553555694cae75e50e9f211f7fe`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[farkas-aux-validation.json](docs/batches/farkas-aux-validation.json)

### FARKAS-SCALAR-BOUND

首11来源仅canonical系数表示、序极限、正负部分、有限和重索引和Nat平移编码辅助。十原private逐项保留完整来源合同与private可见性，不进入公共数学core；不把删除旧编码辅助冒充新增优化数学。0382/83共享极限序闭性、0389/90/91共享Finset不交集规范接口，均无新增公开声明。后续Farkas直接用FG与分离，不依赖这些Nat编码。

原完整来源type与private可见性逐项恢复；canonical为已有数学/组合接口，proof-only Nat编码未提升公共core，源私有辅助数量单列说明。

实现提交：`fc6e4f391259b553555694cae75e50e9f211f7fe`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[farkas-aux-validation.json](docs/batches/farkas-aux-validation.json)

### FARKAS-POSNEG

首11来源仅canonical系数表示、序极限、正负部分、有限和重索引和Nat平移编码辅助。十原private逐项保留完整来源合同与private可见性，不进入公共数学core；不把删除旧编码辅助冒充新增优化数学。0382/83共享极限序闭性、0389/90/91共享Finset不交集规范接口，均无新增公开声明。后续Farkas直接用FG与分离，不依赖这些Nat编码。

原完整来源type与private可见性逐项恢复；canonical为已有数学/组合接口，proof-only Nat编码未提升公共core，源私有辅助数量单列说明。

实现提交：`fc6e4f391259b553555694cae75e50e9f211f7fe`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[farkas-aux-validation.json](docs/batches/farkas-aux-validation.json)

### FARKAS-REINDEX

首11来源仅canonical系数表示、序极限、正负部分、有限和重索引和Nat平移编码辅助。十原private逐项保留完整来源合同与private可见性，不进入公共数学core；不把删除旧编码辅助冒充新增优化数学。0382/83共享极限序闭性、0389/90/91共享Finset不交集规范接口，均无新增公开声明。后续Farkas直接用FG与分离，不依赖这些Nat编码。

原完整来源type与private可见性逐项恢复；canonical为已有数学/组合接口，proof-only Nat编码未提升公共core，源私有辅助数量单列说明。

实现提交：`fc6e4f391259b553555694cae75e50e9f211f7fe`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[farkas-aux-validation.json](docs/batches/farkas-aux-validation.json)

### FARKAS-IRREFLEXIVE

首11来源仅canonical系数表示、序极限、正负部分、有限和重索引和Nat平移编码辅助。十原private逐项保留完整来源合同与private可见性，不进入公共数学core；不把删除旧编码辅助冒充新增优化数学。0382/83共享极限序闭性、0389/90/91共享Finset不交集规范接口，均无新增公开声明。后续Farkas直接用FG与分离，不依赖这些Nat编码。

原完整来源type与private可见性逐项恢复；canonical为已有数学/组合接口，proof-only Nat编码未提升公共core，源私有辅助数量单列说明。

实现提交：`fc6e4f391259b553555694cae75e50e9f211f7fe`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[farkas-aux-validation.json](docs/batches/farkas-aux-validation.json)

### FARKAS-MAX

首11来源仅canonical系数表示、序极限、正负部分、有限和重索引和Nat平移编码辅助。十原private逐项保留完整来源合同与private可见性，不进入公共数学core；不把删除旧编码辅助冒充新增优化数学。0382/83共享极限序闭性、0389/90/91共享Finset不交集规范接口，均无新增公开声明。后续Farkas直接用FG与分离，不依赖这些Nat编码。

原完整来源type与private可见性逐项恢复；canonical为已有数学/组合接口，proof-only Nat编码未提升公共core，源私有辅助数量单列说明。

实现提交：`fc6e4f391259b553555694cae75e50e9f211f7fe`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[farkas-aux-validation.json](docs/batches/farkas-aux-validation.json)

### FARKAS-MEMIMAGE

首11来源仅canonical系数表示、序极限、正负部分、有限和重索引和Nat平移编码辅助。十原private逐项保留完整来源合同与private可见性，不进入公共数学core；不把删除旧编码辅助冒充新增优化数学。0382/83共享极限序闭性、0389/90/91共享Finset不交集规范接口，均无新增公开声明。后续Farkas直接用FG与分离，不依赖这些Nat编码。

原完整来源type与private可见性逐项恢复；canonical为已有数学/组合接口，proof-only Nat编码未提升公共core，源私有辅助数量单列说明。

实现提交：`fc6e4f391259b553555694cae75e50e9f211f7fe`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[farkas-aux-validation.json](docs/batches/farkas-aux-validation.json)

### FARKAS-DISJOINT

首11来源仅canonical系数表示、序极限、正负部分、有限和重索引和Nat平移编码辅助。十原private逐项保留完整来源合同与private可见性，不进入公共数学core；不把删除旧编码辅助冒充新增优化数学。0382/83共享极限序闭性、0389/90/91共享Finset不交集规范接口，均无新增公开声明。后续Farkas直接用FG与分离，不依赖这些Nat编码。

原完整来源type与private可见性逐项恢复；canonical为已有数学/组合接口，proof-only Nat编码未提升公共core，源私有辅助数量单列说明。

实现提交：`fc6e4f391259b553555694cae75e50e9f211f7fe`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[farkas-aux-validation.json](docs/batches/farkas-aux-validation.json)

### FARKAS-MIXED-REPRESENTATION

自由实系数与非负系数组合统一为实span限制NNReal标量后与pointed hull的sup；FG.restrictScalars+FG.sup+fg_iff_exists_fin_generating_family给有限FinN生成族，再延拓到Nat/domain外0，真恢复∃μ:FinsetNat,c:Nat→E，不搬旧Nat平移编码。empty/ne/general三个原入口共享canonicalFG；混合集合闭性复用一般TVS Closed owner，不新增公共数学。

通过FG的FinN族构造μ=rangeN，c j=ifj<N thenv⟨j,hj⟩else0；两原empty/ne前提保留。规范集合为spanℝ(aτ).restrictScalarsNNReal⊔hullℝ(bσ)，其mem_sup与原λ/μ证书逐项对应。

实现提交：`f12a9e7f9eeeda867e05a4c655829bcd8581b069`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[farkas-mixed-validation.json](docs/batches/farkas-mixed-validation.json)

### FARKAS-MIXED-CLOSED

自由实系数与非负系数组合统一为实span限制NNReal标量后与pointed hull的sup；FG.restrictScalars+FG.sup+fg_iff_exists_fin_generating_family给有限FinN生成族，再延拓到Nat/domain外0，真恢复∃μ:FinsetNat,c:Nat→E，不搬旧Nat平移编码。empty/ne/general三个原入口共享canonicalFG；混合集合闭性复用一般TVS Closed owner，不新增公共数学。

原混合集合closed从真Nat表示以及已验收finite cone closed恢复，无额外假设；复用既有本合库new owner不重计新增。

实现提交：`f12a9e7f9eeeda867e05a4c655829bcd8581b069`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[farkas-mixed-validation.json](docs/batches/farkas-mixed-validation.json)

### FARKAS-CONTINUOUS-DUAL

有限自由/非负系数 Farkas统一为连续对偶证书等价，任意有限索引族与Hausdorff局部凸实TVS；不要求Complete、内积或环境有限维。FG+已验收finite-cone closed+ProperCone.hyperplane_separation_point给存在方向；求和/非负性给互斥方向。源Euclidean向量证书在来源层通过Riesz和real_inner_comm完整恢复，保持严格负号。

完整原Farkas经Euclidean Riesz恢复；公共core连续泛函版脱离内积/完备性/环境维数，保留系数证书原形以及严格negative alternative；通用中间表示仅private，不引入重复public helper。

实现提交：`eecb26bdc4d9ce7dd15b280679d4a5956baa028d`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[farkas-final-validation.json](docs/batches/farkas-final-validation.json)

### IMAGE-TAIL-SETS

仅复用条件完备实数的尾集合、下确界、ciSup及单调极限接口；四原数据体含三字段结构与Exists.choose保持来源层。x只全局下有界，tailinf上有界，不增强为x双侧有界。新增private Filter.liminf桥用eventual lowerbounds=union Iic tailinf与sSup_iUnion_Iic；0421仅逻辑投影单列，不宣称分析定理压缩。

全实数条件完备性、非空尾集与原下界条件逐项证明；源choose投影仅作逻辑复用，原数据不替换为任意等值定义。

实现提交：`39d02b3235fbfc1bc64c159773ab390c28e18669`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[image-liminf-validation.json](docs/batches/image-liminf-validation.json)

### IMAGE-TAIL-BOUNDS

仅复用条件完备实数的尾集合、下确界、ciSup及单调极限接口；四原数据体含三字段结构与Exists.choose保持来源层。x只全局下有界，tailinf上有界，不增强为x双侧有界。新增private Filter.liminf桥用eventual lowerbounds=union Iic tailinf与sSup_iUnion_Iic；0421仅逻辑投影单列，不宣称分析定理压缩。

全实数条件完备性、非空尾集与原下界条件逐项证明；源choose投影仅作逻辑复用，原数据不替换为任意等值定义。

实现提交：`39d02b3235fbfc1bc64c159773ab390c28e18669`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[image-liminf-validation.json](docs/batches/image-liminf-validation.json)

### IMAGE-TAIL-INF-MONOTONE

仅复用条件完备实数的尾集合、下确界、ciSup及单调极限接口；四原数据体含三字段结构与Exists.choose保持来源层。x只全局下有界，tailinf上有界，不增强为x双侧有界。新增private Filter.liminf桥用eventual lowerbounds=union Iic tailinf与sSup_iUnion_Iic；0421仅逻辑投影单列，不宣称分析定理压缩。

全实数条件完备性、非空尾集与原下界条件逐项证明；源choose投影仅作逻辑复用，原数据不替换为任意等值定义。

实现提交：`39d02b3235fbfc1bc64c159773ab390c28e18669`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[image-liminf-validation.json](docs/batches/image-liminf-validation.json)

### IMAGE-TAIL-INF-CONVERGENCE

仅复用条件完备实数的尾集合、下确界、ciSup及单调极限接口；四原数据体含三字段结构与Exists.choose保持来源层。x只全局下有界，tailinf上有界，不增强为x双侧有界。新增private Filter.liminf桥用eventual lowerbounds=union Iic tailinf与sSup_iUnion_Iic；0421仅逻辑投影单列，不宣称分析定理压缩。

全实数条件完备性、非空尾集与原下界条件逐项证明；源choose投影仅作逻辑复用，原数据不替换为任意等值定义。

实现提交：`39d02b3235fbfc1bc64c159773ab390c28e18669`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[image-liminf-validation.json](docs/batches/image-liminf-validation.json)

### IMAGE-CHOSEN-LIMIT-VIEWS

仅复用条件完备实数的尾集合、下确界、ciSup及单调极限接口；四原数据体含三字段结构与Exists.choose保持来源层。x只全局下有界，tailinf上有界，不增强为x双侧有界。新增private Filter.liminf桥用eventual lowerbounds=union Iic tailinf与sSup_iUnion_Iic；0421仅逻辑投影单列，不宣称分析定理压缩。

全实数条件完备性、非空尾集与原下界条件逐项证明；源choose投影仅作逻辑复用，原数据不替换为任意等值定义。

实现提交：`39d02b3235fbfc1bc64c159773ab390c28e18669`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[image-liminf-validation.json](docs/batches/image-liminf-validation.json)

### IMAGE-SUPPORT-INEQUALITIES

原Image_subgradient_closed实为支持图的顺序极限闭性；以固定任意s的连续对偶within支持图为公共owner，通过每个测试y的下半连续闭子水平集交集证明。无Convex/Complete/Inner/closed s或x∈s要求，Seminormed实赋范模足够。原InnerProductSpace只经toDualMap连续嵌入恢复，避免自建liminf链及Riesz逆。六基础source复用support表示、inner/const_sub极限、收敛实序列上界及range_mono。

source只需实际原hypotheses，continuous dual generic graph以支持闭子水平证明，不引入原无的凸性/完备性；已完成来源的公共owner保持字节不变。

实现提交：`4b2af6f61b79ba6f4d73f489615b381b6db9d047`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[image-graph-validation.json](docs/batches/image-graph-validation.json)

### IMAGE-PAIRING-LIMIT

原Image_subgradient_closed实为支持图的顺序极限闭性；以固定任意s的连续对偶within支持图为公共owner，通过每个测试y的下半连续闭子水平集交集证明。无Convex/Complete/Inner/closed s或x∈s要求，Seminormed实赋范模足够。原InnerProductSpace只经toDualMap连续嵌入恢复，避免自建liminf链及Riesz逆。六基础source复用support表示、inner/const_sub极限、收敛实序列上界及range_mono。

source只需实际原hypotheses，continuous dual generic graph以支持闭子水平证明，不引入原无的凸性/完备性；已完成来源的公共owner保持字节不变。

实现提交：`4b2af6f61b79ba6f4d73f489615b381b6db9d047`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[image-graph-validation.json](docs/batches/image-graph-validation.json)

### IMAGE-AFFINE-LIMIT

原Image_subgradient_closed实为支持图的顺序极限闭性；以固定任意s的连续对偶within支持图为公共owner，通过每个测试y的下半连续闭子水平集交集证明。无Convex/Complete/Inner/closed s或x∈s要求，Seminormed实赋范模足够。原InnerProductSpace只经toDualMap连续嵌入恢复，避免自建liminf链及Riesz逆。六基础source复用support表示、inner/const_sub极限、收敛实序列上界及range_mono。

source只需实际原hypotheses，continuous dual generic graph以支持闭子水平证明，不引入原无的凸性/完备性；已完成来源的公共owner保持字节不变。

实现提交：`4b2af6f61b79ba6f4d73f489615b381b6db9d047`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[image-graph-validation.json](docs/batches/image-graph-validation.json)

### IMAGE-TRAJECTORY-BOUNDS

原Image_subgradient_closed实为支持图的顺序极限闭性；以固定任意s的连续对偶within支持图为公共owner，通过每个测试y的下半连续闭子水平集交集证明。无Convex/Complete/Inner/closed s或x∈s要求，Seminormed实赋范模足够。原InnerProductSpace只经toDualMap连续嵌入恢复，避免自建liminf链及Riesz逆。六基础source复用support表示、inner/const_sub极限、收敛实序列上界及range_mono。

source只需实际原hypotheses，continuous dual generic graph以支持闭子水平证明，不引入原无的凸性/完备性；已完成来源的公共owner保持字节不变。

实现提交：`4b2af6f61b79ba6f4d73f489615b381b6db9d047`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[image-graph-validation.json](docs/batches/image-graph-validation.json)

### IMAGE-CONTINUOUS-DUAL-CLOSED-GRAPH

原Image_subgradient_closed实为支持图的顺序极限闭性；以固定任意s的连续对偶within支持图为公共owner，通过每个测试y的下半连续闭子水平集交集证明。无Convex/Complete/Inner/closed s或x∈s要求，Seminormed实赋范模足够。原InnerProductSpace只经toDualMap连续嵌入恢复，避免自建liminf链及Riesz逆。六基础source复用support表示、inner/const_sub极限、收敛实序列上界及range_mono。

source只需实际原hypotheses，continuous dual generic graph以支持闭子水平证明，不引入原无的凸性/完备性；已完成来源的公共owner保持字节不变。

实现提交：`4b2af6f61b79ba6f4d73f489615b381b6db9d047`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[image-graph-validation.json](docs/batches/image-graph-validation.json)

### IMAGE-TAIL-INF-MEM

依赖已满足的liminf保序/加法canonical复用，不要求等待原选择子列链。A.hxα直接给GE cobounded，保序不增强A.x全局上界；加法原hAa/hBa与bounded_liminf构造保留。根命名空间le_liminf_add四参数逐项运输。0442Eq.refl仅数据投影逻辑复用，不宣称分析压缩；不把上/下界或非等价性质硬并。

条件完备实数与非空尾Subtype；保序/和的源数据及假设严格保留，逻辑投影不冒充新增分析。

实现提交：`cb060d41d91d3a790d0531958dbc1f06a59f0a29`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[image-operations-validation.json](docs/batches/image-operations-validation.json)

### IMAGE-DOMINATED-TAIL-INF

依赖已满足的liminf保序/加法canonical复用，不要求等待原选择子列链。A.hxα直接给GE cobounded，保序不增强A.x全局上界；加法原hAa/hBa与bounded_liminf构造保留。根命名空间le_liminf_add四参数逐项运输。0442Eq.refl仅数据投影逻辑复用，不宣称分析压缩；不把上/下界或非等价性质硬并。

条件完备实数与非空尾Subtype；保序/和的源数据及假设严格保留，逻辑投影不冒充新增分析。

实现提交：`cb060d41d91d3a790d0531958dbc1f06a59f0a29`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[image-operations-validation.json](docs/batches/image-operations-validation.json)

### IMAGE-TAIL-FAMILY-MONOTONE

依赖已满足的liminf保序/加法canonical复用，不要求等待原选择子列链。A.hxα直接给GE cobounded，保序不增强A.x全局上界；加法原hAa/hBa与bounded_liminf构造保留。根命名空间le_liminf_add四参数逐项运输。0442Eq.refl仅数据投影逻辑复用，不宣称分析压缩；不把上/下界或非等价性质硬并。

条件完备实数与非空尾Subtype；保序/和的源数据及假设严格保留，逻辑投影不冒充新增分析。

实现提交：`cb060d41d91d3a790d0531958dbc1f06a59f0a29`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[image-operations-validation.json](docs/batches/image-operations-validation.json)

### IMAGE-CANONICAL-LIMINF-MONOTONE

依赖已满足的liminf保序/加法canonical复用，不要求等待原选择子列链。A.hxα直接给GE cobounded，保序不增强A.x全局上界；加法原hAa/hBa与bounded_liminf构造保留。根命名空间le_liminf_add四参数逐项运输。0442Eq.refl仅数据投影逻辑复用，不宣称分析压缩；不把上/下界或非等价性质硬并。

条件完备实数与非空尾Subtype；保序/和的源数据及假设严格保留，逻辑投影不冒充新增分析。

实现提交：`cb060d41d91d3a790d0531958dbc1f06a59f0a29`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[image-operations-validation.json](docs/batches/image-operations-validation.json)

### IMAGE-SUM-RANGE-BOUNDS

依赖已满足的liminf保序/加法canonical复用，不要求等待原选择子列链。A.hxα直接给GE cobounded，保序不增强A.x全局上界；加法原hAa/hBa与bounded_liminf构造保留。根命名空间le_liminf_add四参数逐项运输。0442Eq.refl仅数据投影逻辑复用，不宣称分析压缩；不把上/下界或非等价性质硬并。

条件完备实数与非空尾Subtype；保序/和的源数据及假设严格保留，逻辑投影不冒充新增分析。

实现提交：`cb060d41d91d3a790d0531958dbc1f06a59f0a29`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[image-operations-validation.json](docs/batches/image-operations-validation.json)

### IMAGE-SUM-DATA-PROJECTION

依赖已满足的liminf保序/加法canonical复用，不要求等待原选择子列链。A.hxα直接给GE cobounded，保序不增强A.x全局上界；加法原hAa/hBa与bounded_liminf构造保留。根命名空间le_liminf_add四参数逐项运输。0442Eq.refl仅数据投影逻辑复用，不宣称分析压缩；不把上/下界或非等价性质硬并。

条件完备实数与非空尾Subtype；保序/和的源数据及假设严格保留，逻辑投影不冒充新增分析。

实现提交：`cb060d41d91d3a790d0531958dbc1f06a59f0a29`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[image-operations-validation.json](docs/batches/image-operations-validation.json)

### IMAGE-SUM-TAIL-INF-BOUND

依赖已满足的liminf保序/加法canonical复用，不要求等待原选择子列链。A.hxα直接给GE cobounded，保序不增强A.x全局上界；加法原hAa/hBa与bounded_liminf构造保留。根命名空间le_liminf_add四参数逐项运输。0442Eq.refl仅数据投影逻辑复用，不宣称分析压缩；不把上/下界或非等价性质硬并。

条件完备实数与非空尾Subtype；保序/和的源数据及假设严格保留，逻辑投影不冒充新增分析。

实现提交：`cb060d41d91d3a790d0531958dbc1f06a59f0a29`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[image-operations-validation.json](docs/batches/image-operations-validation.json)

### IMAGE-SUM-TAIL-LIMIT

依赖已满足的liminf保序/加法canonical复用，不要求等待原选择子列链。A.hxα直接给GE cobounded，保序不增强A.x全局上界；加法原hAa/hBa与bounded_liminf构造保留。根命名空间le_liminf_add四参数逐项运输。0442Eq.refl仅数据投影逻辑复用，不宣称分析压缩；不把上/下界或非等价性质硬并。

条件完备实数与非空尾Subtype；保序/和的源数据及假设严格保留，逻辑投影不冒充新增分析。

实现提交：`cb060d41d91d3a790d0531958dbc1f06a59f0a29`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[image-operations-validation.json](docs/batches/image-operations-validation.json)

### IMAGE-CANONICAL-LIMINF-ADD

依赖已满足的liminf保序/加法canonical复用，不要求等待原选择子列链。A.hxα直接给GE cobounded，保序不增强A.x全局上界；加法原hAa/hBa与bounded_liminf构造保留。根命名空间le_liminf_add四参数逐项运输。0442Eq.refl仅数据投影逻辑复用，不宣称分析压缩；不把上/下界或非等价性质硬并。

条件完备实数与非空尾Subtype；保序/和的源数据及假设严格保留，逻辑投影不冒充新增分析。

实现提交：`cb060d41d91d3a790d0531958dbc1f06a59f0a29`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[image-operations-validation.json](docs/batches/image-operations-validation.json)

### IMAGE-RECIPROCAL-POSITIVE

保留原Aφ的0=0与后继Aφ_n.choose递归body及两规格，不用任意存在子列替换数据。canonical clusterpoint由原hx/hxα而非x上界给出，434直接复用subseq_tendsto_of_neBot；430近点witness用cluster频繁Ioo。倒数极限、近似inf、shifted squeeze复用既有接口，φ0任意；432仅choose逻辑规格，不称分析归并。

原fulltype/choicebody与边界精度保留，陈述/证明依赖分开；cluster表示非额外有界假设；source数据与canonical存在子列分开验收。

实现提交：`26d61c91fe527f97d906e14e612296ccbe781dd6`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[image-subsequence-validation.json](docs/batches/image-subsequence-validation.json)

### IMAGE-TAIL-INF-EVENTUAL-INTERVAL

保留原Aφ的0=0与后继Aφ_n.choose递归body及两规格，不用任意存在子列替换数据。canonical clusterpoint由原hx/hxα而非x上界给出，434直接复用subseq_tendsto_of_neBot；430近点witness用cluster频繁Ioo。倒数极限、近似inf、shifted squeeze复用既有接口，φ0任意；432仅choose逻辑规格，不称分析归并。

原fulltype/choicebody与边界精度保留，陈述/证明依赖分开；cluster表示非额外有界假设；source数据与canonical存在子列分开验收。

实现提交：`26d61c91fe527f97d906e14e612296ccbe781dd6`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[image-subsequence-validation.json](docs/batches/image-subsequence-validation.json)

### IMAGE-NEAR-INFIMUM-POINT

保留原Aφ的0=0与后继Aφ_n.choose递归body及两规格，不用任意存在子列替换数据。canonical clusterpoint由原hx/hxα而非x上界给出，434直接复用subseq_tendsto_of_neBot；430近点witness用cluster频繁Ioo。倒数极限、近似inf、shifted squeeze复用既有接口，φ0任意；432仅choose逻辑规格，不称分析归并。

原fulltype/choicebody与边界精度保留，陈述/证明依赖分开；cluster表示非额外有界假设；source数据与canonical存在子列分开验收。

实现提交：`26d61c91fe527f97d906e14e612296ccbe781dd6`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[image-subsequence-validation.json](docs/batches/image-subsequence-validation.json)

### IMAGE-RECIPROCAL-LIMIT

保留原Aφ的0=0与后继Aφ_n.choose递归body及两规格，不用任意存在子列替换数据。canonical clusterpoint由原hx/hxα而非x上界给出，434直接复用subseq_tendsto_of_neBot；430近点witness用cluster频繁Ioo。倒数极限、近似inf、shifted squeeze复用既有接口，φ0任意；432仅choose逻辑规格，不称分析归并。

原fulltype/choicebody与边界精度保留，陈述/证明依赖分开；cluster表示非额外有界假设；source数据与canonical存在子列分开验收。

实现提交：`26d61c91fe527f97d906e14e612296ccbe781dd6`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[image-subsequence-validation.json](docs/batches/image-subsequence-validation.json)

### IMAGE-RECIPROCAL-ENDPOINT-LIMITS

保留原Aφ的0=0与后继Aφ_n.choose递归body及两规格，不用任意存在子列替换数据。canonical clusterpoint由原hx/hxα而非x上界给出，434直接复用subseq_tendsto_of_neBot；430近点witness用cluster频繁Ioo。倒数极限、近似inf、shifted squeeze复用既有接口，φ0任意；432仅choose逻辑规格，不称分析归并。

原fulltype/choicebody与边界精度保留，陈述/证明依赖分开；cluster表示非额外有界假设；source数据与canonical存在子列分开验收。

实现提交：`26d61c91fe527f97d906e14e612296ccbe781dd6`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[image-subsequence-validation.json](docs/batches/image-subsequence-validation.json)

### IMAGE-SHIFTED-SQUEEZE

保留原Aφ的0=0与后继Aφ_n.choose递归body及两规格，不用任意存在子列替换数据。canonical clusterpoint由原hx/hxα而非x上界给出，434直接复用subseq_tendsto_of_neBot；430近点witness用cluster频繁Ioo。倒数极限、近似inf、shifted squeeze复用既有接口，φ0任意；432仅choose逻辑规格，不称分析归并。

原fulltype/choicebody与边界精度保留，陈述/证明依赖分开；cluster表示非额外有界假设；source数据与canonical存在子列分开验收。

实现提交：`26d61c91fe527f97d906e14e612296ccbe781dd6`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[image-subsequence-validation.json](docs/batches/image-subsequence-validation.json)

### IMAGE-CHOICE-STEP-WITNESS

保留原Aφ的0=0与后继Aφ_n.choose递归body及两规格，不用任意存在子列替换数据。canonical clusterpoint由原hx/hxα而非x上界给出，434直接复用subseq_tendsto_of_neBot；430近点witness用cluster频繁Ioo。倒数极限、近似inf、shifted squeeze复用既有接口，φ0任意；432仅choose逻辑规格，不称分析归并。

原fulltype/choicebody与边界精度保留，陈述/证明依赖分开；cluster表示非额外有界假设；source数据与canonical存在子列分开验收。

实现提交：`26d61c91fe527f97d906e14e612296ccbe781dd6`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[image-subsequence-validation.json](docs/batches/image-subsequence-validation.json)

### IMAGE-CHOICE-INTERVAL-SPEC

保留原Aφ的0=0与后继Aφ_n.choose递归body及两规格，不用任意存在子列替换数据。canonical clusterpoint由原hx/hxα而非x上界给出，434直接复用subseq_tendsto_of_neBot；430近点witness用cluster频繁Ioo。倒数极限、近似inf、shifted squeeze复用既有接口，φ0任意；432仅choose逻辑规格，不称分析归并。

原fulltype/choicebody与边界精度保留，陈述/证明依赖分开；cluster表示非额外有界假设；source数据与canonical存在子列分开验收。

实现提交：`26d61c91fe527f97d906e14e612296ccbe781dd6`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[image-subsequence-validation.json](docs/batches/image-subsequence-validation.json)

### IMAGE-CHOICE-STRICT-MONOTONE

保留原Aφ的0=0与后继Aφ_n.choose递归body及两规格，不用任意存在子列替换数据。canonical clusterpoint由原hx/hxα而非x上界给出，434直接复用subseq_tendsto_of_neBot；430近点witness用cluster频繁Ioo。倒数极限、近似inf、shifted squeeze复用既有接口，φ0任意；432仅choose逻辑规格，不称分析归并。

原fulltype/choicebody与边界精度保留，陈述/证明依赖分开；cluster表示非额外有界假设；source数据与canonical存在子列分开验收。

实现提交：`26d61c91fe527f97d906e14e612296ccbe781dd6`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[image-subsequence-validation.json](docs/batches/image-subsequence-validation.json)

### IMAGE-CANONICAL-LIMINF-SUBSEQUENCE

保留原Aφ的0=0与后继Aφ_n.choose递归body及两规格，不用任意存在子列替换数据。canonical clusterpoint由原hx/hxα而非x上界给出，434直接复用subseq_tendsto_of_neBot；430近点witness用cluster频繁Ioo。倒数极限、近似inf、shifted squeeze复用既有接口，φ0任意；432仅choose逻辑规格，不称分析归并。

原fulltype/choicebody与边界精度保留，陈述/证明依赖分开；cluster表示非额外有界假设；source数据与canonical存在子列分开验收。

实现提交：`26d61c91fe527f97d906e14e612296ccbe781dd6`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[image-subsequence-validation.json](docs/batches/image-subsequence-validation.json)

### IMAGE-EVENTUAL-PULLBACK

LSC事件经Tendsto拉回、原bounded复合数据、收敛/常值数据四原体保留。实数仅条件完备，454用Filter.le_liminf_iff：hfa供GE cobounded，LSC供eventual lower与下界；不能套CompleteLinearOrder接口。普通liminf与常值liminf各复用对应canonical，不强并；452Eq.refl仅逻辑投影。可绕过choice子列链，不新增公共定义或定理。

原fulltype/data及收敛条件完整；一般过滤器运输/条件完备liminf和数据投影分别记录，不冒充新增分析。

实现提交：`7ee19fc87d8c82ad7cba227a65cb73242256d85e`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[image-limits-validation.json](docs/batches/image-limits-validation.json)

### IMAGE-LSC-LOWER-BOUNDED

LSC事件经Tendsto拉回、原bounded复合数据、收敛/常值数据四原体保留。实数仅条件完备，454用Filter.le_liminf_iff：hfa供GE cobounded，LSC供eventual lower与下界；不能套CompleteLinearOrder接口。普通liminf与常值liminf各复用对应canonical，不强并；452Eq.refl仅逻辑投影。可绕过choice子列链，不新增公共定义或定理。

原fulltype/data及收敛条件完整；一般过滤器运输/条件完备liminf和数据投影分别记录，不冒充新增分析。

实现提交：`7ee19fc87d8c82ad7cba227a65cb73242256d85e`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[image-limits-validation.json](docs/batches/image-limits-validation.json)

### IMAGE-COMPOSITION-DATA-PROJECTION

LSC事件经Tendsto拉回、原bounded复合数据、收敛/常值数据四原体保留。实数仅条件完备，454用Filter.le_liminf_iff：hfa供GE cobounded，LSC供eventual lower与下界；不能套CompleteLinearOrder接口。普通liminf与常值liminf各复用对应canonical，不强并；452Eq.refl仅逻辑投影。可绕过choice子列链，不新增公共定义或定理。

原fulltype/data及收敛条件完整；一般过滤器运输/条件完备liminf和数据投影分别记录，不冒充新增分析。

实现提交：`7ee19fc87d8c82ad7cba227a65cb73242256d85e`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[image-limits-validation.json](docs/batches/image-limits-validation.json)

### IMAGE-COMPOSITION-SUBSEQ-EVENTUAL

LSC事件经Tendsto拉回、原bounded复合数据、收敛/常值数据四原体保留。实数仅条件完备，454用Filter.le_liminf_iff：hfa供GE cobounded，LSC供eventual lower与下界；不能套CompleteLinearOrder接口。普通liminf与常值liminf各复用对应canonical，不强并；452Eq.refl仅逻辑投影。可绕过choice子列链，不新增公共定义或定理。

原fulltype/data及收敛条件完整；一般过滤器运输/条件完备liminf和数据投影分别记录，不冒充新增分析。

实现提交：`7ee19fc87d8c82ad7cba227a65cb73242256d85e`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[image-limits-validation.json](docs/batches/image-limits-validation.json)

### IMAGE-LSC-CANONICAL-LIMINF

LSC事件经Tendsto拉回、原bounded复合数据、收敛/常值数据四原体保留。实数仅条件完备，454用Filter.le_liminf_iff：hfa供GE cobounded，LSC供eventual lower与下界；不能套CompleteLinearOrder接口。普通liminf与常值liminf各复用对应canonical，不强并；452Eq.refl仅逻辑投影。可绕过choice子列链，不新增公共定义或定理。

原fulltype/data及收敛条件完整；一般过滤器运输/条件完备liminf和数据投影分别记录，不冒充新增分析。

实现提交：`7ee19fc87d8c82ad7cba227a65cb73242256d85e`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[image-limits-validation.json](docs/batches/image-limits-validation.json)

### IMAGE-CONVERGENT-RANGE-BOUNDS

LSC事件经Tendsto拉回、原bounded复合数据、收敛/常值数据四原体保留。实数仅条件完备，454用Filter.le_liminf_iff：hfa供GE cobounded，LSC供eventual lower与下界；不能套CompleteLinearOrder接口。普通liminf与常值liminf各复用对应canonical，不强并；452Eq.refl仅逻辑投影。可绕过choice子列链，不新增公共定义或定理。

原fulltype/data及收敛条件完整；一般过滤器运输/条件完备liminf和数据投影分别记录，不冒充新增分析。

实现提交：`7ee19fc87d8c82ad7cba227a65cb73242256d85e`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[image-limits-validation.json](docs/batches/image-limits-validation.json)

### IMAGE-CONVERGENT-LIMINF

LSC事件经Tendsto拉回、原bounded复合数据、收敛/常值数据四原体保留。实数仅条件完备，454用Filter.le_liminf_iff：hfa供GE cobounded，LSC供eventual lower与下界；不能套CompleteLinearOrder接口。普通liminf与常值liminf各复用对应canonical，不强并；452Eq.refl仅逻辑投影。可绕过choice子列链，不新增公共定义或定理。

原fulltype/data及收敛条件完整；一般过滤器运输/条件完备liminf和数据投影分别记录，不冒充新增分析。

实现提交：`7ee19fc87d8c82ad7cba227a65cb73242256d85e`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[image-limits-validation.json](docs/batches/image-limits-validation.json)

### IMAGE-CONSTANT-SEQUENCE-LIMIT

LSC事件经Tendsto拉回、原bounded复合数据、收敛/常值数据四原体保留。实数仅条件完备，454用Filter.le_liminf_iff：hfa供GE cobounded，LSC供eventual lower与下界；不能套CompleteLinearOrder接口。普通liminf与常值liminf各复用对应canonical，不强并；452Eq.refl仅逻辑投影。可绕过choice子列链，不新增公共定义或定理。

原fulltype/data及收敛条件完整；一般过滤器运输/条件完备liminf和数据投影分别记录，不冒充新增分析。

实现提交：`7ee19fc87d8c82ad7cba227a65cb73242256d85e`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[image-limits-validation.json](docs/batches/image-limits-validation.json)

### IMAGE-CONSTANT-LIMINF

LSC事件经Tendsto拉回、原bounded复合数据、收敛/常值数据四原体保留。实数仅条件完备，454用Filter.le_liminf_iff：hfa供GE cobounded，LSC供eventual lower与下界；不能套CompleteLinearOrder接口。普通liminf与常值liminf各复用对应canonical，不强并；452Eq.refl仅逻辑投影。可绕过choice子列链，不新增公共定义或定理。

原fulltype/data及收敛条件完整；一般过滤器运输/条件完备liminf和数据投影分别记录，不冒充新增分析。

实现提交：`7ee19fc87d8c82ad7cba227a65cb73242256d85e`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[image-limits-validation.json](docs/batches/image-limits-validation.json)

### IMAGE-TRACE-DATA-PROJECTIONS

保留原fx/gy trace数据body与全部原参数，最后12辅助不等式全部canonical复用；Eq.refl仅逻辑投影，lowerLSC/innerlimit/liminf加法的特化组合明确分别依赖，不能说单一le_liminf_add自动给全部结论。gy/hag/innerlimit不增加f/lsc/nonempty参数；无Convex/Complete。声明DAG直接原数据，proof仅既有接口，不倒调483/484闭图，无循环。

原所有数据与条件保真，逻辑投影单列，分析特化/组合复用明确supporting来源；不借已合闭图循环恢复。

实现提交：`1f90eb99e4bef30913c1c3866b0be880c5328754`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[image-tail-validation.json](docs/batches/image-tail-validation.json)

### IMAGE-OBJECTIVE-TRACE-UPPER

保留原fx/gy trace数据body与全部原参数，最后12辅助不等式全部canonical复用；Eq.refl仅逻辑投影，lowerLSC/innerlimit/liminf加法的特化组合明确分别依赖，不能说单一le_liminf_add自动给全部结论。gy/hag/innerlimit不增加f/lsc/nonempty参数；无Convex/Complete。声明DAG直接原数据，proof仅既有接口，不倒调483/484闭图，无循环。

原所有数据与条件保真，逻辑投影单列，分析特化/组合复用明确supporting来源；不借已合闭图循环恢复。

实现提交：`1f90eb99e4bef30913c1c3866b0be880c5328754`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[image-tail-validation.json](docs/batches/image-tail-validation.json)

### IMAGE-PAIRING-TRACE-UPPER

保留原fx/gy trace数据body与全部原参数，最后12辅助不等式全部canonical复用；Eq.refl仅逻辑投影，lowerLSC/innerlimit/liminf加法的特化组合明确分别依赖，不能说单一le_liminf_add自动给全部结论。gy/hag/innerlimit不增加f/lsc/nonempty参数；无Convex/Complete。声明DAG直接原数据，proof仅既有接口，不倒调483/484闭图，无循环。

原所有数据与条件保真，逻辑投影单列，分析特化/组合复用明确supporting来源；不借已合闭图循环恢复。

实现提交：`1f90eb99e4bef30913c1c3866b0be880c5328754`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[image-tail-validation.json](docs/batches/image-tail-validation.json)

### IMAGE-SUPPORT-SUM-LIMINF-UPPER

保留原fx/gy trace数据body与全部原参数，最后12辅助不等式全部canonical复用；Eq.refl仅逻辑投影，lowerLSC/innerlimit/liminf加法的特化组合明确分别依赖，不能说单一le_liminf_add自动给全部结论。gy/hag/innerlimit不增加f/lsc/nonempty参数；无Convex/Complete。声明DAG直接原数据，proof仅既有接口，不倒调483/484闭图，无循环。

原所有数据与条件保真，逻辑投影单列，分析特化/组合复用明确supporting来源；不借已合闭图循环恢复。

实现提交：`1f90eb99e4bef30913c1c3866b0be880c5328754`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[image-tail-validation.json](docs/batches/image-tail-validation.json)

### IMAGE-OBJECTIVE-TRACE-LIMINF

保留原fx/gy trace数据body与全部原参数，最后12辅助不等式全部canonical复用；Eq.refl仅逻辑投影，lowerLSC/innerlimit/liminf加法的特化组合明确分别依赖，不能说单一le_liminf_add自动给全部结论。gy/hag/innerlimit不增加f/lsc/nonempty参数；无Convex/Complete。声明DAG直接原数据，proof仅既有接口，不倒调483/484闭图，无循环。

原所有数据与条件保真，逻辑投影单列，分析特化/组合复用明确supporting来源；不借已合闭图循环恢复。

实现提交：`1f90eb99e4bef30913c1c3866b0be880c5328754`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[image-tail-validation.json](docs/batches/image-tail-validation.json)

### IMAGE-PAIRING-TRACE-LIMINF

保留原fx/gy trace数据body与全部原参数，最后12辅助不等式全部canonical复用；Eq.refl仅逻辑投影，lowerLSC/innerlimit/liminf加法的特化组合明确分别依赖，不能说单一le_liminf_add自动给全部结论。gy/hag/innerlimit不增加f/lsc/nonempty参数；无Convex/Complete。声明DAG直接原数据，proof仅既有接口，不倒调483/484闭图，无循环。

原所有数据与条件保真，逻辑投影单列，分析特化/组合复用明确supporting来源；不借已合闭图循环恢复。

实现提交：`1f90eb99e4bef30913c1c3866b0be880c5328754`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[image-tail-validation.json](docs/batches/image-tail-validation.json)

### IMAGE-TRACE-LIMIT-SUM-LOWER

保留原fx/gy trace数据body与全部原参数，最后12辅助不等式全部canonical复用；Eq.refl仅逻辑投影，lowerLSC/innerlimit/liminf加法的特化组合明确分别依赖，不能说单一le_liminf_add自动给全部结论。gy/hag/innerlimit不增加f/lsc/nonempty参数；无Convex/Complete。声明DAG直接原数据，proof仅既有接口，不倒调483/484闭图，无循环。

原所有数据与条件保真，逻辑投影单列，分析特化/组合复用明确supporting来源；不借已合闭图循环恢复。

实现提交：`1f90eb99e4bef30913c1c3866b0be880c5328754`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[image-tail-validation.json](docs/batches/image-tail-validation.json)

### IMAGE-CANONICAL-TRACE-SUM-LOWER

保留原fx/gy trace数据body与全部原参数，最后12辅助不等式全部canonical复用；Eq.refl仅逻辑投影，lowerLSC/innerlimit/liminf加法的特化组合明确分别依赖，不能说单一le_liminf_add自动给全部结论。gy/hag/innerlimit不增加f/lsc/nonempty参数；无Convex/Complete。声明DAG直接原数据，proof仅既有接口，不倒调483/484闭图，无循环。

原所有数据与条件保真，逻辑投影单列，分析特化/组合复用明确supporting来源；不借已合闭图循环恢复。

实现提交：`1f90eb99e4bef30913c1c3866b0be880c5328754`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[image-tail-validation.json](docs/batches/image-tail-validation.json)

### QUASICONVEX-SUBLEVEL-TANGENT

原拟凸一阶必要条件是一般局部极大/正切锥导数非正接口在凸子水平集上的特化。原完整binder保留，公共canonical接口不要求Inner或Complete；原epsilon证明改由quasiconvex子水平凸性、segment到正切锥与within导数组合，不依赖旧定量微分估计，无新增平行API。

原HasFDerivAt/成员/拟凸与非严格函数值比较完整恢复；新proof不需要旧epsilon辅助链，旧source额外实例保留。

实现提交：`a21459fb69019b02c318e47fa29fde7214f465d2`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[quasiconvex-validation.json](docs/batches/quasiconvex-validation.json)

### GRAD-DIV-ABS

六原来源逐项保留：绝对值/范数除法、正数倒数反序、代数消去和梯度倒数链式法则各归canonical。0604/0606共享倒数反序；0605允许任意符号b/d，非新分析；0607直接scalar inverse derivative+chain+gradient/FDeriv桥，不依赖旧epsilon辅助602–606。原CompleteSpace与全部假设/显隐参数保留；0新公共API，不因文件文档提到div就伪造source。

原stmt不变，旧proof内辅助不影响canonical新proofDAG；逻辑代数与分析接口分开计。

实现提交：`6aa98977dbafe8fa2abfea8086d14d8abca9fe45`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[gradient-div-validation.json](docs/batches/gradient-div-validation.json)

### GRAD-DIV-NORM

六原来源逐项保留：绝对值/范数除法、正数倒数反序、代数消去和梯度倒数链式法则各归canonical。0604/0606共享倒数反序；0605允许任意符号b/d，非新分析；0607直接scalar inverse derivative+chain+gradient/FDeriv桥，不依赖旧epsilon辅助602–606。原CompleteSpace与全部假设/显隐参数保留；0新公共API，不因文件文档提到div就伪造source。

原stmt不变，旧proof内辅助不影响canonical新proofDAG；逻辑代数与分析接口分开计。

实现提交：`6aa98977dbafe8fa2abfea8086d14d8abca9fe45`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[gradient-div-validation.json](docs/batches/gradient-div-validation.json)

### GRAD-DIV-RECIPROCAL-ORDER

六原来源逐项保留：绝对值/范数除法、正数倒数反序、代数消去和梯度倒数链式法则各归canonical。0604/0606共享倒数反序；0605允许任意符号b/d，非新分析；0607直接scalar inverse derivative+chain+gradient/FDeriv桥，不依赖旧epsilon辅助602–606。原CompleteSpace与全部假设/显隐参数保留；0新公共API，不因文件文档提到div就伪造source。

原stmt不变，旧proof内辅助不影响canonical新proofDAG；逻辑代数与分析接口分开计。

实现提交：`6aa98977dbafe8fa2abfea8086d14d8abca9fe45`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[gradient-div-validation.json](docs/batches/gradient-div-validation.json)

### GRAD-DIV-CANCELLATION

六原来源逐项保留：绝对值/范数除法、正数倒数反序、代数消去和梯度倒数链式法则各归canonical。0604/0606共享倒数反序；0605允许任意符号b/d，非新分析；0607直接scalar inverse derivative+chain+gradient/FDeriv桥，不依赖旧epsilon辅助602–606。原CompleteSpace与全部假设/显隐参数保留；0新公共API，不因文件文档提到div就伪造source。

原stmt不变，旧proof内辅助不影响canonical新proofDAG；逻辑代数与分析接口分开计。

实现提交：`6aa98977dbafe8fa2abfea8086d14d8abca9fe45`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[gradient-div-validation.json](docs/batches/gradient-div-validation.json)

### GRAD-DIV-INVERSE-CHAIN

六原来源逐项保留：绝对值/范数除法、正数倒数反序、代数消去和梯度倒数链式法则各归canonical。0604/0606共享倒数反序；0605允许任意符号b/d，非新分析；0607直接scalar inverse derivative+chain+gradient/FDeriv桥，不依赖旧epsilon辅助602–606。原CompleteSpace与全部假设/显隐参数保留；0新公共API，不因文件文档提到div就伪造source。

原stmt不变，旧proof内辅助不影响canonical新proofDAG；逻辑代数与分析接口分开计。

实现提交：`6aa98977dbafe8fa2abfea8086d14d8abca9fe45`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[gradient-div-validation.json](docs/batches/gradient-div-validation.json)

### FRECHET-LIMINF-EPSILON-BRIDGE

New nonconvex Frechet core uses epsilon local support in continuous dual over arbitrary real normed space;vector view is toDualMap preimage without CompleteSpace. Original quotient/EReal liminf definitions and full bodies remain in adapter,with unelided complete equivalence proof including bottom punctured filter. No conversion to convex subdifferential and no unproved vector/dual limiting identification.

Source quotient-liminf to epsilon equivalence is a separate complete source bridge;public membership API is definitional normalization,not a claim that original quotient proof was trivial.

实现提交：`e05fea277314eae5dba43654a9afbdd6e5c3d0f9`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[frechet-foundation-validation.json](docs/batches/frechet-foundation-validation.json)

### FRECHET-ADDITION

Nonconvex support rules generalized to arbitrary real normed continuous dual;nonnegative scaling includeszero. Sequential limiting is a vector construction retaining both basepoint andfunction-value convergence,not a dual limiting preimage. Original source643/644/645 bodies retained;forall-indexed convergence normalization has explicit two-way certificate.647/653 share constant-witness inclusion,653 additionallyneeds localminZero652. NoComplete/convexity added,no redundantpublic domain/critical aliases.

Dual generalization or sourcevectorconstantsequence composition;all exactoriginaltypes recovered.

实现提交：`4a6af57db42fccb3260a3ee7414b1f63fe345420`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[frechet-basic-validation.json](docs/batches/frechet-basic-validation.json)

### FRECHET-NONNEGATIVE-SCALING

Nonconvex support rules generalized to arbitrary real normed continuous dual;nonnegative scaling includeszero. Sequential limiting is a vector construction retaining both basepoint andfunction-value convergence,not a dual limiting preimage. Original source643/644/645 bodies retained;forall-indexed convergence normalization has explicit two-way certificate.647/653 share constant-witness inclusion,653 additionallyneeds localminZero652. NoComplete/convexity added,no redundantpublic domain/critical aliases.

Dual generalization or sourcevectorconstantsequence composition;all exactoriginaltypes recovered.

实现提交：`4a6af57db42fccb3260a3ee7414b1f63fe345420`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[frechet-basic-validation.json](docs/batches/frechet-basic-validation.json)

### FRECHET-LOCAL-MINIMUM

Nonconvex support rules generalized to arbitrary real normed continuous dual;nonnegative scaling includeszero. Sequential limiting is a vector construction retaining both basepoint andfunction-value convergence,not a dual limiting preimage. Original source643/644/645 bodies retained;forall-indexed convergence normalization has explicit two-way certificate.647/653 share constant-witness inclusion,653 additionallyneeds localminZero652. NoComplete/convexity added,no redundantpublic domain/critical aliases.

Dual generalization or sourcevectorconstantsequence composition;all exactoriginaltypes recovered.

实现提交：`4a6af57db42fccb3260a3ee7414b1f63fe345420`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[frechet-basic-validation.json](docs/batches/frechet-basic-validation.json)

### VECTOR-LIMITING-CONSTANT-WITNESSES

Nonconvex support rules generalized to arbitrary real normed continuous dual;nonnegative scaling includeszero. Sequential limiting is a vector construction retaining both basepoint andfunction-value convergence,not a dual limiting preimage. Original source643/644/645 bodies retained;forall-indexed convergence normalization has explicit two-way certificate.647/653 share constant-witness inclusion,653 additionallyneeds localminZero652. NoComplete/convexity added,no redundantpublic domain/critical aliases.

Dual generalization or sourcevectorconstantsequence composition;all exactoriginaltypes recovered.

实现提交：`4a6af57db42fccb3260a3ee7414b1f63fe345420`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[frechet-basic-validation.json](docs/batches/frechet-basic-validation.json)

### FRECHET-CONVEX-BRIDGE

Convex Frechet-to-global support bridge in arbitrary real normed dual uses convex epsilon perturbation,canonical local-to-global minimum,and epsilon tozero. Opposite-function uniqueness uses newadd,privatezero via existing convexSingleton,and mapinjectivity forsourcevector. NoInner/Complete/continuity added. Two source conclusions recover exactly;private zero lemma remains private,no publichelper or fake name-count reduction.

No count compression claimed;abstraction removes innerproduct/complete frompublic interface,source retained. Private helper is notpublic API cost.

实现提交：`f39c7a1937aa0493fb2e932431f1a9a57366c172`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[frechet-convex-validation.json](docs/batches/frechet-convex-validation.json)

### FRECHET-OPPOSITE-UNIQUENESS

Convex Frechet-to-global support bridge in arbitrary real normed dual uses convex epsilon perturbation,canonical local-to-global minimum,and epsilon tozero. Opposite-function uniqueness uses newadd,privatezero via existing convexSingleton,and mapinjectivity forsourcevector. NoInner/Complete/continuity added. Two source conclusions recover exactly;private zero lemma remains private,no publichelper or fake name-count reduction.

No count compression claimed;abstraction removes innerproduct/complete frompublic interface,source retained. Private helper is notpublic API cost.

实现提交：`f39c7a1937aa0493fb2e932431f1a9a57366c172`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[frechet-convex-validation.json](docs/batches/frechet-convex-validation.json)

### FRECHET-DERIVATIVE-CHARACTERIZATION

Pointwise Frechet derivative characterizes opposite local supports,determines support singleton,and translates supports under adding a pointwise differentiable function. Arbitrary real normed dual,noInner/Complete/global differentiability/gradientcontinuity inpublic API. Original four gradient statements retain their CompleteSpace andall original binders;657659share pointtranslation,659existentialdecomposition also needs derivative support andadd. No newdefinition/helper.

Allsource fulltypes andstronger original gradient prerequisites retained;public pointNormedSpace abstract API.

实现提交：`78bc9176fcbafd17cf3ff4171405dc61ed6df899`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[frechet-smooth-validation.json](docs/batches/frechet-smooth-validation.json)

### FRECHET-DIFFERENTIABLE-SINGLETON

Pointwise Frechet derivative characterizes opposite local supports,determines support singleton,and translates supports under adding a pointwise differentiable function. Arbitrary real normed dual,noInner/Complete/global differentiability/gradientcontinuity inpublic API. Original four gradient statements retain their CompleteSpace andall original binders;657659share pointtranslation,659existentialdecomposition also needs derivative support andadd. No newdefinition/helper.

Allsource fulltypes andstronger original gradient prerequisites retained;public pointNormedSpace abstract API.

实现提交：`78bc9176fcbafd17cf3ff4171405dc61ed6df899`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[frechet-smooth-validation.json](docs/batches/frechet-smooth-validation.json)

### FRECHET-SMOOTH-SUM

Pointwise Frechet derivative characterizes opposite local supports,determines support singleton,and translates supports under adding a pointwise differentiable function. Arbitrary real normed dual,noInner/Complete/global differentiability/gradientcontinuity inpublic API. Original four gradient statements retain their CompleteSpace andall original binders;657659share pointtranslation,659existentialdecomposition also needs derivative support andadd. No newdefinition/helper.

Allsource fulltypes andstronger original gradient prerequisites retained;public pointNormedSpace abstract API.

实现提交：`78bc9176fcbafd17cf3ff4171405dc61ed6df899`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[frechet-smooth-validation.json](docs/batches/frechet-smooth-validation.json)

### VECTOR-LIMITING-SMOOTH-SINGLETON

Vector limiting smooth singleton/translation use a provided derivative in the Riesz range at every point andgradientfield ContinuousAt atbase,noComplete. Truevector witnesses andfunction-value convergence preserved through add/sub. Two publicproofs independent;source660Minkowski recovery composes both,so separatedecompositionunit. Original656/660 Complete/globalgradient/globalcontinuous/gcon parameters allretained;unusedgcon isnotdeleted. No dual-limiting substitution orRiesz inverse,0helpers/defs.

Sourcefulltype preserved;normedinner noCompletepublic API;Minkowskineedsbothsingleton andtranslation,not singleowner independently sufficient.

实现提交：`3cafa380dce86a3f439b3602a0f175c116736498`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[limiting-smooth-validation.json](docs/batches/limiting-smooth-validation.json)

### VECTOR-LIMITING-SMOOTH-DECOMPOSITION

Vector limiting smooth singleton/translation use a provided derivative in the Riesz range at every point andgradientfield ContinuousAt atbase,noComplete. Truevector witnesses andfunction-value convergence preserved through add/sub. Two publicproofs independent;source660Minkowski recovery composes both,so separatedecompositionunit. Original656/660 Complete/globalgradient/globalcontinuous/gcon parameters allretained;unusedgcon isnotdeleted. No dual-limiting substitution orRiesz inverse,0helpers/defs.

Sourcefulltype preserved;normedinner noCompletepublic API;Minkowskineedsbothsingleton andtranslation,not singleowner independently sufficient.

实现提交：`3cafa380dce86a3f439b3602a0f175c116736498`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[limiting-smooth-validation.json](docs/batches/limiting-smooth-validation.json)

### NONCONVEX-PROXIMAL-NECESSARY

Three nonconvex proximal necessary conditions share one public vector Frechet support theorem for canonical prox[f.toEReal]. No convexity/completeness/continuity/existence assumption. Square-norm FDeriv and local Fermat plus point smooth translation give y-x. Source661 additionally uses accepted positive inverse scaling651;source662 additionally uses accepted Frechet-to-limiting inclusion647. Full original CompleteSpace contracts retained for all three;not a claim that the public primary alone independently implies all three.

Original fulltypes kept including Complete;positive scaling and limiting inclusion are separate accepted dependencies.

实现提交：`a0fe3be960092748a90981f66e0826027989d1a7`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[nonconvex-proximal-validation.json](docs/batches/nonconvex-proximal-validation.json)

### KL-VALUE-GRAPH-CLOSURE

KLfoundation keeps exactFrechet/value/limiting graph source data,adds one public noComplete value-matched closure iff.666 uses canonical closedclosure membership with explicit value convergence,not unconditionalordinary closedgraph.673/675 use derivative/ENNReal conversion,676679 share generalorder multiplication evenat infinity,680 originalconstantpredicate data retained,681 canonicalsingleton image. No publicparallelgraphdefs/helpers. Originalapos andallfulltypes retained.

Fullsourceexact.666valueconvergenceexplicit;allfiniteandinfiniteENNRealcases;aposretained.

实现提交：`91c7cc9a093624fcbde74722b09966768768064e`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[kl-foundation-validation.json](docs/batches/kl-foundation-validation.json)

### KL-VALUE-GRAPH-SEQUENTIAL

KLfoundation keeps exactFrechet/value/limiting graph source data,adds one public noComplete value-matched closure iff.666 uses canonical closedclosure membership with explicit value convergence,not unconditionalordinary closedgraph.673/675 use derivative/ENNReal conversion,676679 share generalorder multiplication evenat infinity,680 originalconstantpredicate data retained,681 canonicalsingleton image. No publicparallelgraphdefs/helpers. Originalapos andallfulltypes retained.

Fullsourceexact.666valueconvergenceexplicit;allfiniteandinfiniteENNRealcases;aposretained.

实现提交：`91c7cc9a093624fcbde74722b09966768768064e`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[kl-foundation-validation.json](docs/batches/kl-foundation-validation.json)

### KL-LINEAR-DERIVATIVE

KLfoundation keeps exactFrechet/value/limiting graph source data,adds one public noComplete value-matched closure iff.666 uses canonical closedclosure membership with explicit value convergence,not unconditionalordinary closedgraph.673/675 use derivative/ENNReal conversion,676679 share generalorder multiplication evenat infinity,680 originalconstantpredicate data retained,681 canonicalsingleton image. No publicparallelgraphdefs/helpers. Originalapos andallfulltypes retained.

Fullsourceexact.666valueconvergenceexplicit;allfiniteandinfiniteENNRealcases;aposretained.

实现提交：`91c7cc9a093624fcbde74722b09966768768064e`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[kl-foundation-validation.json](docs/batches/kl-foundation-validation.json)

### KL-ENNREAL-RECIPROCAL

KLfoundation keeps exactFrechet/value/limiting graph source data,adds one public noComplete value-matched closure iff.666 uses canonical closedclosure membership with explicit value convergence,not unconditionalordinary closedgraph.673/675 use derivative/ENNReal conversion,676679 share generalorder multiplication evenat infinity,680 originalconstantpredicate data retained,681 canonicalsingleton image. No publicparallelgraphdefs/helpers. Originalapos andallfulltypes retained.

Fullsourceexact.666valueconvergenceexplicit;allfiniteandinfiniteENNRealcases;aposretained.

实现提交：`91c7cc9a093624fcbde74722b09966768768064e`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[kl-foundation-validation.json](docs/batches/kl-foundation-validation.json)

### KL-ENNREAL-PRODUCT-ORDER

KLfoundation keeps exactFrechet/value/limiting graph source data,adds one public noComplete value-matched closure iff.666 uses canonical closedclosure membership with explicit value convergence,not unconditionalordinary closedgraph.673/675 use derivative/ENNReal conversion,676679 share generalorder multiplication evenat infinity,680 originalconstantpredicate data retained,681 canonicalsingleton image. No publicparallelgraphdefs/helpers. Originalapos andallfulltypes retained.

Fullsourceexact.666valueconvergenceexplicit;allfiniteandinfiniteENNRealcases;aposretained.

实现提交：`91c7cc9a093624fcbde74722b09966768768064e`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[kl-foundation-validation.json](docs/batches/kl-foundation-validation.json)

### KL-CONSTANT-VALUE

KLfoundation keeps exactFrechet/value/limiting graph source data,adds one public noComplete value-matched closure iff.666 uses canonical closedclosure membership with explicit value convergence,not unconditionalordinary closedgraph.673/675 use derivative/ENNReal conversion,676679 share generalorder multiplication evenat infinity,680 originalconstantpredicate data retained,681 canonicalsingleton image. No publicparallelgraphdefs/helpers. Originalapos andallfulltypes retained.

Fullsourceexact.666valueconvergenceexplicit;allfiniteandinfiniteENNRealcases;aposretained.

实现提交：`91c7cc9a093624fcbde74722b09966768768064e`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[kl-foundation-validation.json](docs/batches/kl-foundation-validation.json)

### KL-DESINGULARIZER-POSITIVE

Originalfive-fieldKLdesingularizer predicate abstracted topublicProp witharbitraryradius;η>0 remainsKLneighborhood obligation. Positivity followscanonical strictMonoOn_of_deriv_pos with0endpoint continuity andC1onIoo;linearconstructor permitsanypositive slope andindependentradius.Original667bodykeptwithrflsetbridge,668strictpositivitydespiteoldname,674specificc/2 recovered.1definition2primarytheorems0helpers.

Originalparametersand5fields intact;linearhasindependentradius,strictpositiveonlyinterior.

实现提交：`0ce6beb9141463d9477d084b70240d8da8feab48`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[desingularizer-validation.json](docs/batches/desingularizer-validation.json)

### KL-DESINGULARIZER-LINEAR

Originalfive-fieldKLdesingularizer predicate abstracted topublicProp witharbitraryradius;η>0 remainsKLneighborhood obligation. Positivity followscanonical strictMonoOn_of_deriv_pos with0endpoint continuity andC1onIoo;linearconstructor permitsanypositive slope andindependentradius.Original667bodykeptwithrflsetbridge,668strictpositivitydespiteoldname,674specificc/2 recovered.1definition2primarytheorems0helpers.

Originalparametersand5fields intact;linearhasindependentradius,strictpositiveonlyinterior.

实现提交：`0ce6beb9141463d9477d084b70240d8da8feab48`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[desingularizer-validation.json](docs/batches/desingularizer-validation.json)

### KL-NONCRITICAL-SLOPE

670abstracted asTopologicalSpace scalarobjective/ENNReal slopeKL withpositive radius,neighborhood,truefivefielddesingularizerandstrictvalueband;no finite slope oractive-domain restriction added.669fixedφrealtoReal+domain,671globaldomainpredicate,672fixedφreparameterizedobjectiveslope all exactsource-onlydata,not conflated.677 uses complementball ofclosedFrechetvaluejetclosure (not ordinarygraph),retainingnormu-x+normfu-fx.678 linearφ,c/2bandandcanonicalENNReal multiplication allowempty subdiff/∞.NoComplete/Convex/fcontinuous/Proper.1publicdef2primary0helpers.

Sourcefulltypes exact,noComplete;space/valuecloseness preserved. Emptyset→∞allowed.

实现提交：`1dca8324b46a6b40d7983ff02ad0a1a4226e63c4`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[kl-noncritical-validation.json](docs/batches/kl-noncritical-validation.json)

### KL-NONCRITICAL-POINT

670abstracted asTopologicalSpace scalarobjective/ENNReal slopeKL withpositive radius,neighborhood,truefivefielddesingularizerandstrictvalueband;no finite slope oractive-domain restriction added.669fixedφrealtoReal+domain,671globaldomainpredicate,672fixedφreparameterizedobjectiveslope all exactsource-onlydata,not conflated.677 uses complementball ofclosedFrechetvaluejetclosure (not ordinarygraph),retainingnormu-x+normfu-fx.678 linearφ,c/2bandandcanonicalENNReal multiplication allowempty subdiff/∞.NoComplete/Convex/fcontinuous/Proper.1publicdef2primary0helpers.

Sourcefulltypes exact,noComplete;space/valuecloseness preserved. Emptyset→∞allowed.

实现提交：`1dca8324b46a6b40d7983ff02ad0a1a4226e63c4`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[kl-noncritical-validation.json](docs/batches/kl-noncritical-validation.json)

### KL-UNIFORMIZATION

Compactuniformization ofHasKLAt forarbitraryscalarobjective/ENNReal slopeonPseudoMetricSpace. Finite neighborhood subcoverviaIsCompact.elim_nhds_subcover_nhdsSet' andMetric.mem_nhdsSet_iff replacesoldopen-coverchain;commonradiusFinset.inf',privatefinite-sumdesingularizer,deriv_fun_sum andsingle_le_sum+ENNRealorder. EmptyΩlinearbranch;noProper/Complete/Inner/no677678dependency. Source682exacttoRealneighborhood restoredonlyafteru∈Ωsuppliesnonempty;no globalfalseemptysettoReal equivalence.1publictheorem0helpers0defs.

Fullsource682contractrecoveredincludingallΩ/φquantifiersandinfEDist.toRealneighborhood;genericthickeningform usesonlyPseudoMetricSpace.

实现提交：`617377a553b503de1e061b4d4ac4929def618149`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[kl-uniform-validation.json](docs/batches/kl-uniform-validation.json)

### L1-MAP-CONTINUITY

L1threeconcretedata l1/f/σ retainedsource-only,originalfinBasis choiceandbasisnormweights unchanged. ModernPiLp=WithLp wrapping uses toLp/ofLp inverse certificates,pointwisef andsingle bridge;689originalPiLp-valuedlambda translated bytoLp bijection,not weakenedtojustcoordinates.8props canonicalbasis/coordinate/L1norm/injectivity,687688689 sharebasisaction.693splits independentpurealgebra finite signed-combination (noNormed/Inner/finiteDim) fromweightedballrecovery usingoriginalnormcoordinates/sum_repr/convexHull_add. Nonemptyindices/oldhn≠0 mandatoryfor693;allotherdata/injectivity allowFin0.1newprimary0helpers/defs.

Allsourcefulltypes retained;modernPiLp sourcePiLpvaluedlambda usesbijectiveWithLpwrapper;weightnormandfinBasis unchanged.693hn mandatory;0dimvalid elsewhere.

实现提交：`507fb64187e7023ddd39f2efab8e647a6735acb3`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[l1space-validation.json](docs/batches/l1space-validation.json)

### L1-BASIS-EVALUATION

L1threeconcretedata l1/f/σ retainedsource-only,originalfinBasis choiceandbasisnormweights unchanged. ModernPiLp=WithLp wrapping uses toLp/ofLp inverse certificates,pointwisef andsingle bridge;689originalPiLp-valuedlambda translated bytoLp bijection,not weakenedtojustcoordinates.8props canonicalbasis/coordinate/L1norm/injectivity,687688689 sharebasisaction.693splits independentpurealgebra finite signed-combination (noNormed/Inner/finiteDim) fromweightedballrecovery usingoriginalnormcoordinates/sum_repr/convexHull_add. Nonemptyindices/oldhn≠0 mandatoryfor693;allotherdata/injectivity allowFin0.1newprimary0helpers/defs.

Allsourcefulltypes retained;modernPiLp sourcePiLpvaluedlambda usesbijectiveWithLpwrapper;weightnormandfinBasis unchanged.693hn mandatory;0dimvalid elsewhere.

实现提交：`507fb64187e7023ddd39f2efab8e647a6735acb3`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[l1space-validation.json](docs/batches/l1space-validation.json)

### L1-COORDINATE-COLLAPSE

L1threeconcretedata l1/f/σ retainedsource-only,originalfinBasis choiceandbasisnormweights unchanged. ModernPiLp=WithLp wrapping uses toLp/ofLp inverse certificates,pointwisef andsingle bridge;689originalPiLp-valuedlambda translated bytoLp bijection,not weakenedtojustcoordinates.8props canonicalbasis/coordinate/L1norm/injectivity,687688689 sharebasisaction.693splits independentpurealgebra finite signed-combination (noNormed/Inner/finiteDim) fromweightedballrecovery usingoriginalnormcoordinates/sum_repr/convexHull_add. Nonemptyindices/oldhn≠0 mandatoryfor693;allotherdata/injectivity allowFin0.1newprimary0helpers/defs.

Allsourcefulltypes retained;modernPiLp sourcePiLpvaluedlambda usesbijectiveWithLpwrapper;weightnormandfinBasis unchanged.693hn mandatory;0dimvalid elsewhere.

实现提交：`507fb64187e7023ddd39f2efab8e647a6735acb3`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[l1space-validation.json](docs/batches/l1space-validation.json)

### L1-COORDINATE-DECOMPOSITION

L1threeconcretedata l1/f/σ retainedsource-only,originalfinBasis choiceandbasisnormweights unchanged. ModernPiLp=WithLp wrapping uses toLp/ofLp inverse certificates,pointwisef andsingle bridge;689originalPiLp-valuedlambda translated bytoLp bijection,not weakenedtojustcoordinates.8props canonicalbasis/coordinate/L1norm/injectivity,687688689 sharebasisaction.693splits independentpurealgebra finite signed-combination (noNormed/Inner/finiteDim) fromweightedballrecovery usingoriginalnormcoordinates/sum_repr/convexHull_add. Nonemptyindices/oldhn≠0 mandatoryfor693;allotherdata/injectivity allowFin0.1newprimary0helpers/defs.

Allsourcefulltypes retained;modernPiLp sourcePiLpvaluedlambda usesbijectiveWithLpwrapper;weightnormandfinBasis unchanged.693hn mandatory;0dimvalid elsewhere.

实现提交：`507fb64187e7023ddd39f2efab8e647a6735acb3`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[l1space-validation.json](docs/batches/l1space-validation.json)

### L1-WEIGHTED-NORM

L1threeconcretedata l1/f/σ retainedsource-only,originalfinBasis choiceandbasisnormweights unchanged. ModernPiLp=WithLp wrapping uses toLp/ofLp inverse certificates,pointwisef andsingle bridge;689originalPiLp-valuedlambda translated bytoLp bijection,not weakenedtojustcoordinates.8props canonicalbasis/coordinate/L1norm/injectivity,687688689 sharebasisaction.693splits independentpurealgebra finite signed-combination (noNormed/Inner/finiteDim) fromweightedballrecovery usingoriginalnormcoordinates/sum_repr/convexHull_add. Nonemptyindices/oldhn≠0 mandatoryfor693;allotherdata/injectivity allowFin0.1newprimary0helpers/defs.

Allsourcefulltypes retained;modernPiLp sourcePiLpvaluedlambda usesbijectiveWithLpwrapper;weightnormandfinBasis unchanged.693hn mandatory;0dimvalid elsewhere.

实现提交：`507fb64187e7023ddd39f2efab8e647a6735acb3`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[l1space-validation.json](docs/batches/l1space-validation.json)

### L1-BALL-POLYTOPE-RECOVERY

L1threeconcretedata l1/f/σ retainedsource-only,originalfinBasis choiceandbasisnormweights unchanged. ModernPiLp=WithLp wrapping uses toLp/ofLp inverse certificates,pointwisef andsingle bridge;689originalPiLp-valuedlambda translated bytoLp bijection,not weakenedtojustcoordinates.8props canonicalbasis/coordinate/L1norm/injectivity,687688689 sharebasisaction.693splits independentpurealgebra finite signed-combination (noNormed/Inner/finiteDim) fromweightedballrecovery usingoriginalnormcoordinates/sum_repr/convexHull_add. Nonemptyindices/oldhn≠0 mandatoryfor693;allotherdata/injectivity allowFin0.1newprimary0helpers/defs.

Allsourcefulltypes retained;modernPiLp sourcePiLpvaluedlambda usesbijectiveWithLpwrapper;weightnormandfinBasis unchanged.693hn mandatory;0dimvalid elsewhere.

实现提交：`507fb64187e7023ddd39f2efab8e647a6735acb3`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[l1space-validation.json](docs/batches/l1space-validation.json)

### L1-WEIGHTED-MAP-INJECTIVE

L1threeconcretedata l1/f/σ retainedsource-only,originalfinBasis choiceandbasisnormweights unchanged. ModernPiLp=WithLp wrapping uses toLp/ofLp inverse certificates,pointwisef andsingle bridge;689originalPiLp-valuedlambda translated bytoLp bijection,not weakenedtojustcoordinates.8props canonicalbasis/coordinate/L1norm/injectivity,687688689 sharebasisaction.693splits independentpurealgebra finite signed-combination (noNormed/Inner/finiteDim) fromweightedballrecovery usingoriginalnormcoordinates/sum_repr/convexHull_add. Nonemptyindices/oldhn≠0 mandatoryfor693;allotherdata/injectivity allowFin0.1newprimary0helpers/defs.

Allsourcefulltypes retained;modernPiLp sourcePiLpvaluedlambda usesbijectiveWithLpwrapper;weightnormandfinBasis unchanged.693hn mandatory;0dimvalid elsewhere.

实现提交：`507fb64187e7023ddd39f2efab8e647a6735acb3`；状态：`accepted`。

证据：[architecture-001-validation.json](docs/architecture-001-validation.json)、[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)、[l1space-validation.json](docs/batches/l1space-validation.json)

### CVX-BALL-BOUNDED

凸函数在整球上的上界经中心反射和中点凸性给下界；公开接口只需半赋范空间，不要求T0、正半径、完备或有限维。

原815来源ID、原4.13完整类型及8条原结论均独立保留恢复证书；不加强假设。

实现提交：`7245e7619167d8787b9905bce8ebaf004348b9e4`；状态：`accepted`。

证据：[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)

### CVX-SHRUNK-BALL-LIPSCHITZ

有界与仅有上界两个来源共用mathlib缩球Lipschitz存在接口；399先经整球有界性，398直接复用canonical。单元的有界性依赖只服务399恢复，不表示mathlib接口依赖新owner。保留r-ε及NNReal常数，Seminormed+T0仅在证明内构造同底层Normed实例。

原815来源ID、原4.13完整类型及8条原结论均独立保留恢复证书；不加强假设。

实现提交：`7245e7619167d8787b9905bce8ebaf004348b9e4`；状态：`accepted`。

证据：[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)

### CVX-LOCAL-UPPER-LIPSCHITZ

全域上界及逐点邻域上界都是canonical TFAE局部有界条件的特化；显式处理空集，不补t⊆s，来源402的FiniteDim实例即使证明不用仍保留。

原815来源ID、原4.13完整类型及8条原结论均独立保留恢复证书；不加强假设。

实现提交：`7245e7619167d8787b9905bce8ebaf004348b9e4`；状态：`accepted`。

证据：[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)

### CVX-FINITE-CONTINUITY

有限维凸函数连续性及局部上界来源复用已有连续性；401在闭小球上用紧性提取上界。保留原开、凸、内积及有限维条件，无新Complete假设。

原815来源ID、原4.13完整类型及8条原结论均独立保留恢复证书；不加强假设。

实现提交：`7245e7619167d8787b9905bce8ebaf004348b9e4`；状态：`accepted`。

证据：[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)

### CVX-FINITE-LOCAL-LIPSCHITZ

原有限维内积空间局部Lipschitz结论是既有一般有限维赋范空间接口的直接特化，不新造同义定理。

原815来源ID、原4.13完整类型及8条原结论均独立保留恢复证书；不加强假设。

实现提交：`7245e7619167d8787b9905bce8ebaf004348b9e4`；状态：`accepted`。

证据：[architecture-002-validation.json](docs/architecture-002-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)

### CNSTR-ACTIVE-SUBSET

等式索引包含于活动集直接复用Finset并集包含。

原815项完整；本批4props中3数学canonical复用、1逻辑展开；不宣称多对一归并。

实现提交：`8318f78a93eea9d5b12f799d0b9ec19b7be74acf`；状态：`accepted`。

证据：[architecture-003-validation.json](docs/architecture-003-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)

### CNSTR-AFFINE-EXPANSION

原IsLinear_iff仅定义展开，以固定Lean core Iff.rfl恢复；这是逻辑正规化，不是实质数学归并或新增数学定理。

原815项完整；本批4props中3数学canonical复用、1逻辑展开；不宣称多对一归并。

实现提交：`8318f78a93eea9d5b12f799d0b9ec19b7be74acf`；状态：`accepted`。

证据：[architecture-003-validation.json](docs/architecture-003-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)

### CNSTR-AFFINE-SYMMETRY

仿射内积左右表示等价由real_inner_comm恢复；原无Complete不补。

原815项完整；本批4props中3数学canonical复用、1逻辑展开；不宣称多对一归并。

实现提交：`8318f78a93eea9d5b12f799d0b9ec19b7be74acf`；状态：`accepted`。

证据：[architecture-003-validation.json](docs/architecture-003-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)

### CNSTR-LINEARIZED-CONVEX

线性化方向精确表示为含等式梯度正负与活动不等式梯度的dualcone，再用PointedCone.convex；空约束与inactive排除均验证。

原815项完整；本批4props中3数学canonical复用、1逻辑展开；不宣称多对一归并。

实现提交：`8318f78a93eea9d5b12f799d0b9ec19b7be74acf`；状态：`accepted`。

证据：[architecture-003-validation.json](docs/architecture-003-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)

### CNSTR-TANGENT-NECESSARY

四条原始必要条件共用canonical局部极小导数在正切锥非负接口；源层保留4.13序列cone精确定义并证明到现代cone的包含。等式取两侧符号，active不等式取值0；旧全域Differentiable/Complete保持。

原10完整statement/假设保持，4条cone原stmt通过legacy定义和单向桥恢复；无新publicAPI。

实现提交：`fc7d8c662a295eeb63b38a4bfb55b06c1a60a07e`；状态：`accepted`。

证据：[architecture-004-validation.json](docs/architecture-004-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)

### CNSTR-C1-GRADIENT

取c′=gradient c，连续性复用已经入库的C¹梯度连续接口；邻域梯度证据用ContDiffAt.eventually。与0629/0630跨批次共享已存在owner，不新增公共定理。

原10完整statement/假设保持，4条cone原stmt通过legacy定义和单向桥恢复；无新publicAPI。

实现提交：`fc7d8c662a295eeb63b38a4bfb55b06c1a60a07e`；状态：`accepted`。

证据：[architecture-004-validation.json](docs/architecture-004-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)

### CNSTR-C1-DIFFERENTIABLE

原有限族逐点可微直接由C¹推出，保留原unusedComplete；无需依赖梯度连续场构造。

原10完整statement/假设保持，4条cone原stmt通过legacy定义和单向桥恢复；无新publicAPI。

实现提交：`fc7d8c662a295eeb63b38a4bfb55b06c1a60a07e`；状态：`accepted`。

证据：[architecture-004-validation.json](docs/architecture-004-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)

### CNSTR-INACTIVE-POSITIVE

inactive约束在基点可行且非零故严格正，canonical连续保严格不等式+有限交提取统一球半径；原陈述无LICQ，不增加。

原10完整statement/假设保持，4条cone原stmt通过legacy定义和单向桥恢复；无新publicAPI。

实现提交：`fc7d8c662a295eeb63b38a4bfb55b06c1a60a07e`；状态：`accepted`。

证据：[architecture-004-validation.json](docs/architecture-004-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)

### CNSTR-NEIGHBORHOOD-GRADIENT

C¹在邻域仍C¹，逐点导数转换为gradient证据；sourceComplete保持，不新增并行接口。

原10完整statement/假设保持，4条cone原stmt通过legacy定义和单向桥恢复；无新publicAPI。

实现提交：`fc7d8c662a295eeb63b38a4bfb55b06c1a60a07e`；状态：`accepted`。

证据：[architecture-004-validation.json](docs/architecture-004-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)

### CNSTR-FINITE-GRADIENT

两个有限约束族的邻域梯度证据通过canonical有限eventually全称交换与交合并，保留原索引与Complete。

原10完整statement/假设保持，4条cone原stmt通过legacy定义和单向桥恢复；无新publicAPI。

实现提交：`fc7d8c662a295eeb63b38a4bfb55b06c1a60a07e`；状态：`accepted`。

证据：[architecture-004-validation.json](docs/architecture-004-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)

### CNSTR-STRICT-DERIVATIVE

点上C¹经canonical严格Frechet导数直接得到二变量little-o，再以Riesz梯度表示恢复；不用原长邻域估计证明，原Complete仍保留。

原10完整statement/假设保持，4条cone原stmt通过legacy定义和单向桥恢复；无新publicAPI。

实现提交：`fc7d8c662a295eeb63b38a4bfb55b06c1a60a07e`；状态：`accepted`。

证据：[architecture-004-validation.json](docs/architecture-004-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)

### CNSTR-INACTIVE-DIRECTION

可行点的inactive约束严格正，连续保严格不等式沿射线恢复闭区间上正性；不增加Complete。

原8完整statement/假设保持，现代Euclidean强制转换显式运输；无新publicAPI。

实现提交：`9c3d753d205186a13f8d26fdb9846e447cae4a22`；状态：`accepted`。

证据：[architecture-005-validation.json](docs/architecture-005-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)

### CNSTR-FINITE-CLOSED-INTERVAL

有限eventually全称交换提取共同正半径，再取半径一半保留闭区间右端点；保留原Nonempty。

原8完整statement/假设保持，现代Euclidean强制转换显式运输；无新publicAPI。

实现提交：`9c3d753d205186a13f8d26fdb9846e447cae4a22`；状态：`accepted`。

证据：[architecture-005-validation.json](docs/architecture-005-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)

### CNSTR-ALL-INACTIVE-DIRECTION

组合逐约束正性与有限共同区间；空inactive集显式处理，不增加非空或Complete。

原8完整statement/假设保持，现代Euclidean强制转换显式运输；无新publicAPI。

实现提交：`9c3d753d205186a13f8d26fdb9846e447cae4a22`；状态：`accepted`。

证据：[architecture-005-validation.json](docs/architecture-005-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)

### CNSTR-LICQ-DIMENSION

线性无关有限族基数不超过finrank，保留原LICQ数据和维数参数。

原8完整statement/假设保持，现代Euclidean强制转换显式运输；无新publicAPI。

实现提交：`9c3d753d205186a13f8d26fdb9846e447cae4a22`；状态：`accepted`。

证据：[architecture-005-validation.json](docs/architecture-005-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)

### CNSTR-LICQ-ROW-RANK

通过WithLp线性等价运输原Euclidean梯度到显式ofLp坐标，再复用独立行族满秩。

原8完整statement/假设保持，现代Euclidean强制转换显式运输；无新publicAPI。

实现提交：`9c3d753d205186a13f8d26fdb9846e447cae4a22`；状态：`accepted`。

证据：[architecture-005-validation.json](docs/architecture-005-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)

### CNSTR-MATRIX-COORDINATES

现代Euclidean坐标ofLp显式运输原强制转换；任意行索引不增加Fintype。

原8完整statement/假设保持，现代Euclidean强制转换显式运输；无新publicAPI。

实现提交：`9c3d753d205186a13f8d26fdb9846e447cae4a22`；状态：`accepted`。

证据：[architecture-005-validation.json](docs/architecture-005-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)

### CNSTR-SQUARE-KERNEL-RANK

等维核为零等价满射及矩阵rank，transpose另用rank_transpose；两个独立有限索引宇宙，含零维。

原8完整statement/假设保持，现代Euclidean强制转换显式运输；无新publicAPI。

实现提交：`9c3d753d205186a13f8d26fdb9846e447cae4a22`；状态：`accepted`。

证据：[architecture-005-validation.json](docs/architecture-005-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)

### CNSTR-INVERSE-NORM

可逆CLM的antilipschitz邻域逆像与norm趋零邻域结合；保留原v≠0及任意m，不从调用处加入active维数条件。

原9完整statement/假设保持，legacycone/affine常数及KKT任意domain与乘子条件保持；无新publicAPI。

实现提交：`1b007f3ba424ad33f7d6836fd9156b13bdf57b36`；状态：`accepted`。

证据：[architecture-006-validation.json](docs/architecture-006-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)

### CNSTR-GIVEN-CQ-DESCENT

给定旧序列cone与线性化方向相等后复用已验收必要条件；保留原全域Differentiable，不加入LICQ。

原9完整statement/假设保持，legacycone/affine常数及KKT任意domain与乘子条件保持；无新publicAPI。

实现提交：`1b007f3ba424ad33f7d6836fd9156b13bdf57b36`；状态：`accepted`。

证据：[architecture-006-validation.json](docs/architecture-006-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)

### CNSTR-SUBTYPE-SUM

交集子类型到原索引的单射，范围外零项消去；复用一般Fintype求和，不新增优化辅助。

原9完整statement/假设保持，legacycone/affine常数及KKT任意domain与乘子条件保持；无新publicAPI。

实现提交：`1b007f3ba424ad33f7d6836fd9156b13bdf57b36`；状态：`accepted`。

证据：[architecture-006-validation.json](docs/architecture-006-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)

### CNSTR-AFFINE-REPRESENTATION

LinearCQ字段抽取与既有inner交换表示桥；原affine常数b保留，明确不声称新数学定理。

原9完整statement/假设保持，legacycone/affine常数及KKT任意domain与乘子条件保持；无新publicAPI。

实现提交：`1b007f3ba424ad33f7d6836fd9156b13bdf57b36`；状态：`accepted`。

证据：[architecture-006-validation.json](docs/architecture-006-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)

### CNSTR-AFFINE-GRADIENT

线性泛函导数通过已验收HasGradientAt.add_const给仿射梯度；与0555共享CALC-ADD owner，不新增公开包装。

原9完整statement/假设保持，legacycone/affine常数及KKT任意domain与乘子条件保持；无新publicAPI。

实现提交：`1b007f3ba424ad33f7d6836fd9156b13bdf57b36`；状态：`accepted`。

证据：[architecture-006-validation.json](docs/architecture-006-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)

### CNSTR-GIVEN-CQ-KKT

既有mixedFarkas连续对偶证书经已验收Euclidean桥、有限和与零延拓恢复给定CQ的KKT：原任意domain及globalDifferentiable保留，乘子非负、互补性和Lagrange梯度0；不加入LICQ。

原9完整statement/假设保持，legacycone/affine常数及KKT任意domain与乘子条件保持；无新publicAPI。

实现提交：`1b007f3ba424ad33f7d6836fd9156b13bdf57b36`；状态：`accepted`。

证据：[architecture-006-validation.json](docs/architecture-006-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)

### CNSTR-KERNEL-BASIS

由独立梯度行给满秩，rank-nullity确定核维数，再用一般Module.finBasis与线性独立恢复补基矩阵及秩；原坐标ofLp运输，不造LICQ专用公共对象。

原4完整statement/假设和767binder次序保持，ofLp/CLM.toLinearMap显式运输；769任意m，无新publicAPI。

实现提交：`99b22bcf0da8982ac58ead93c2a2931f419f61aa`；状态：`accepted`。

证据：[architecture-007-validation.json](docs/architecture-007-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)

### CNSTR-ORTHOGONAL-BLOCK

任意正交满秩矩阵块的单射性经堆叠矩阵、方阵核/像条件和两种Gram秩等式组合；非LICQ/非梯度限定，Gram等式仅辅助，原binder次序保持。

原4完整statement/假设和767binder次序保持，ofLp/CLM.toLinearMap显式运输；769任意m，无新publicAPI。

实现提交：`99b22bcf0da8982ac58ead93c2a2931f419f61aa`；状态：`accepted`。

证据：[architecture-007-validation.json](docs/architecture-007-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)

### CNSTR-ROW-STRICT-DERIVATIVE

点上C¹直接给严格Frechet导数，经已知梯度与矩阵行坐标恒等运输；保留原c/gradc/A/Jz及定义等式，无LICQ，不依赖旧757。

原4完整statement/假设和767binder次序保持，ofLp/CLM.toLinearMap显式运输；769任意m，无新publicAPI。

实现提交：`99b22bcf0da8982ac58ead93c2a2931f419f61aa`；状态：`accepted`。

证据：[architecture-007-validation.json](docs/architecture-007-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)

### CNSTR-IMPLICIT-SEQUENCE

给定严格导数和满射，经canonical隐函数eventual方程与隐函数连续极限，沿1/k恢复原N+d序列；原任意m保留，允许m>n，不补activecard维数约束。

原4完整statement/假设和767binder次序保持，ofLp/CLM.toLinearMap显式运输；769任意m，无新publicAPI。

实现提交：`99b22bcf0da8982ac58ead93c2a2931f419f61aa`；状态：`accepted`。

证据：[architecture-007-validation.json](docs/architecture-007-validation.json)、[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)

### CNSTR-LICQ-CQ

LICQ补核后用canonical局部逆的取值、右逆、逆导数和斜率极限完整构造4.13序列切锥见证；子集和相等两来源共用四接口组合，不能记为二合一。反向用已验收必要条件，无v非零新假设。

Five original full statements recovered without stronger assumptions; preserve815source IDs, original C1/global Differentiable/domain=univ/legacycone/signs.

实现提交：`1f98a0aab27166dab15e4e106cf2cd60812b68da`；状态：`accepted`。

证据：[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)

### CNSTR-LICQ-KKT

LICQ先给旧序列CQ，再由已验收给定CQ的混合Farkas证书恢复KKT；保留global目标可微、正负号及互补。

Five original full statements recovered without stronger assumptions; preserve815source IDs, original C1/global Differentiable/domain=univ/legacycone/signs.

实现提交：`1f98a0aab27166dab15e4e106cf2cd60812b68da`；状态：`accepted`。

证据：[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)

### CNSTR-AFFINE-CQ

一般赋范空间仿射射线共享公共接口：无限等式/活动族、有限非活动族、点上连续/严格正和domain邻域；来源经仿射梯度表示构造δ/(k+1)序列，反向用必要条件。无新Complete/有限维/非零方向假设。

Five original full statements recovered without stronger assumptions; preserve815source IDs, original C1/global Differentiable/domain=univ/legacycone/signs.

实现提交：`1f98a0aab27166dab15e4e106cf2cd60812b68da`；状态：`accepted`。

证据：[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)

### CNSTR-AFFINE-CQ-KKT

仿射CQ和已验收给定CQ/KKT组合，复用同一个mixed Farkas主接口；不新增平行KKT包装。

Five original full statements recovered without stronger assumptions; preserve815source IDs, original C1/global Differentiable/domain=univ/legacycone/signs.

实现提交：`1f98a0aab27166dab15e4e106cf2cd60812b68da`；状态：`accepted`。

证据：[architecture-009-validation.json](docs/architecture-009-validation.json)、[architecture-010-validation.json](docs/architecture-010-validation.json)

### DUAL-EMPTY-VALUES

空原域/可行集的inf与空域q分别由一般空集sInf/空集双iInf规范化，完整来源恢复，三个入口并不等价。

All24 full original statements and5data bodies preserved; arbitraryType/Complete omission/OrderedSemiring decomposition/empty primal qtop and realdual0 retained. Not19to3: record order, algebra, calculus and substantive dual interfaces separately.

实现提交：`c1b190182e5279a168946fc3fb3d8eaa85767938`；状态：`accepted`。

证据：[architecture-010-validation.json](docs/architecture-010-validation.json)

### DUAL-ORDER-BOUNDS

一般上确界成员界与非空域双iInf严格小于top；各自不同目标，不称二合一。

All24 full original statements and5data bodies preserved; arbitraryType/Complete omission/OrderedSemiring decomposition/empty primal qtop and realdual0 retained. Not19to3: record order, algebra, calculus and substantive dual interfaces separately.

实现提交：`c1b190182e5279a168946fc3fb3d8eaa85767938`；状态：`accepted`。

证据：[architecture-010-validation.json](docs/architecture-010-validation.json)

### DUAL-EXTREMUM-VALUES

可行成员+EReal序嵌入与sInf/sSup、一般IsMinOn.iInf_eq组合恢复原极值对应；IsMinOn本身不推出可行性。三来源四公共序接口，非三合一。

All24 full original statements and5data bodies preserved; arbitraryType/Complete omission/OrderedSemiring decomposition/empty primal qtop and realdual0 retained. Not19to3: record order, algebra, calculus and substantive dual interfaces separately.

实现提交：`c1b190182e5279a168946fc3fb3d8eaa85767938`；状态：`accepted`。

证据：[architecture-010-validation.json](docs/architecture-010-validation.json)

### DUAL-WEAK-VALUES

三种弱对偶来源共享总penalty非正的值界；非空域另排除两端无穷后运输toReal，最后版本显式处理空域。保留任意原Type E，无范数/内积/凸性/非空条件。

All24 full original statements and5data bodies preserved; arbitraryType/Complete omission/OrderedSemiring decomposition/empty primal qtop and realdual0 retained. Not19to3: record order, algebra, calculus and substantive dual interfaces separately.

实现提交：`c1b190182e5279a168946fc3fb3d8eaa85767938`；状态：`accepted`。

证据：[architecture-010-validation.json](docs/architecture-010-validation.json)

### DUAL-CONCAVE-SUM

一般有限凹函数和追加既有Convex/Function，任意不同值域β、仅DistribMulAction，无domain Module/有序环/DecidableEq；显式Convex d保留空和。原OrderedSemiring三类等价拆分和三个universe保真。

All24 full original statements and5data bodies preserved; arbitraryType/Complete omission/OrderedSemiring decomposition/empty primal qtop and realdual0 retained. Not19to3: record order, algebra, calculus and substantive dual interfaces separately.

实现提交：`c1b190182e5279a168946fc3fb3d8eaa85767938`；状态：`accepted`。

证据：[architecture-010-validation.json](docs/architecture-010-validation.json)

### DUAL-CONVEX-LAGRANGIAN

凸目标减去非负加权凹约束的组合闭包；仅空等式族，完整原KKT/Complete保留。共享通用有限和，不新增优化专用闭包包装。

All24 full original statements and5data bodies preserved; arbitraryType/Complete omission/OrderedSemiring decomposition/empty primal qtop and realdual0 retained. Not19to3: record order, algebra, calculus and substantive dual interfaces separately.

实现提交：`c1b190182e5279a168946fc3fb3d8eaa85767938`；状态：`accepted`。

证据：[architecture-010-validation.json](docs/architecture-010-validation.json)

### DUAL-DIFFERENTIABLE-LAGRANGIAN

有限线性组合点可微的canonical闭包，原Complete明确omit，无全局可微或完备性增加。

All24 full original statements and5data bodies preserved; arbitraryType/Complete omission/OrderedSemiring decomposition/empty primal qtop and realdual0 retained. Not19to3: record order, algebra, calculus and substantive dual interfaces separately.

实现提交：`c1b190182e5279a168946fc3fb3d8eaa85767938`；状态：`accepted`。

证据：[architecture-010-validation.json](docs/architecture-010-validation.json)

### DUAL-COMPLEMENTARY-VALUE

经既有符号/枚举桥复用canonical lagrangian_apply，等式和/逐项互补给总罚项零并规范化点值；sum_eq_zero仅supporting proof，不计实质对偶归并；无需tau空或IsMinOn。

All24 full original statements and5data bodies preserved; arbitraryType/Complete omission/OrderedSemiring decomposition/empty primal qtop and realdual0 retained. Not19to3: record order, algebra, calculus and substantive dual interfaces separately.

实现提交：`c1b190182e5279a168946fc3fb3d8eaa85767938`；状态：`accepted`。

证据：[architecture-010-validation.json](docs/architecture-010-validation.json)

### DUAL-KKT-ATTAINMENT

凸一阶最优性先给Lagrangian极小点，新总罚项为零接口给有限q；三个原入口分别恢复双inf取值、EReal强对偶值与显式dual可行，保留原hg和所有点可微假设，不推无条件strongduality。

All24 full original statements and5data bodies preserved; arbitraryType/Complete omission/OrderedSemiring decomposition/empty primal qtop and realdual0 retained. Not19to3: record order, algebra, calculus and substantive dual interfaces separately.

实现提交：`c1b190182e5279a168946fc3fb3d8eaa85767938`；状态：`accepted`。

证据：[architecture-010-validation.json](docs/architecture-010-validation.json)

### DUAL-OPTIMAL-MULTIPLIERS

弱对偶全局上界+attainment有限值+显式dual可行组合，完整恢复给定KKT乘子为dual全局最大。主要目标保留两条值接口，不能以一个中间步骤冒充整条来源等价。

All24 full original statements and5data bodies preserved; arbitraryType/Complete omission/OrderedSemiring decomposition/empty primal qtop and realdual0 retained. Not19to3: record order, algebra, calculus and substantive dual interfaces separately.

实现提交：`c1b190182e5279a168946fc3fb3d8eaa85767938`；状态：`accepted`。

证据：[architecture-010-validation.json](docs/architecture-010-validation.json)

### ADMM-CONVEX-CONTINUITY

直接复用有限维实凸函数在开域的连续性，保留原Setting与有限维参数；不依赖KKT命题证明。

Exact sourcebinders retained;generic29/35 noFD/ADMM andbothComplete,34noComplete,ADMMSetting/FD untouched. Only source19mapped;not24to14;5logicalresources separated.

实现提交：`3b1a6089fccf9025eb493f50e44a76a5091edbef`；状态：`accepted`。

证据：[architecture-011-validation.json](docs/architecture-011-validation.json)

### ADMM-AFFINE-PAIRING-CONVEX

线性泛函凸性与仿射预合成共同承接两块配对凸性；逐来源各用两接口，无新增包装。

Exact sourcebinders retained;generic29/35 noFD/ADMM andbothComplete,34noComplete,ADMMSetting/FD untouched. Only source19mapped;not24to14;5logicalresources separated.

实现提交：`3b1a6089fccf9025eb493f50e44a76a5091edbef`；状态：`accepted`。

证据：[architecture-011-validation.json](docs/architecture-011-validation.json)

### ADMM-AFFINE-QUADRATIC-CONVEX

共享既有half平方范数凸性、仿射预合成、非负rho缩放；原rho>0保留。

Exact sourcebinders retained;generic29/35 noFD/ADMM andbothComplete,34noComplete,ADMMSetting/FD untouched. Only source19mapped;not24to14;5logicalresources separated.

实现提交：`3b1a6089fccf9025eb493f50e44a76a5091edbef`；状态：`accepted`。

证据：[architecture-011-validation.json](docs/architecture-011-validation.json)

### ADMM-CONSTANT-GRADIENT

常数函数梯度直接复用mathlib，不增加优化定理。

Exact sourcebinders retained;generic29/35 noFD/ADMM andbothComplete,34noComplete,ADMMSetting/FD untouched. Only source19mapped;not24to14;5logicalresources separated.

实现提交：`3b1a6089fccf9025eb493f50e44a76a5091edbef`；状态：`accepted`。

证据：[architecture-011-validation.json](docs/architecture-011-validation.json)

### ADMM-AFFINE-PAIRING-GRADIENT

通用线性配对梯度由CLM导数和adjoint配对组合；仿射常数平移复用已接受CALC-ADD。29无ADMM参数和有限维要求；原双Complete保留。

Exact sourcebinders retained;generic29/35 noFD/ADMM andbothComplete,34noComplete,ADMMSetting/FD untouched. Only source19mapped;not24to14;5logicalresources separated.

实现提交：`3b1a6089fccf9025eb493f50e44a76a5091edbef`；状态：`accepted`。

证据：[architecture-011-validation.json](docs/architecture-011-validation.json)

### ADMM-PAIRING-CONTINUITY

通过线性映射连续和内积连续直接恢复；已取消对梯度证明的依赖。

Exact sourcebinders retained;generic29/35 noFD/ADMM andbothComplete,34noComplete,ADMMSetting/FD untouched. Only source19mapped;not24to14;5logicalresources separated.

实现提交：`3b1a6089fccf9025eb493f50e44a76a5091edbef`；状态：`accepted`。

证据：[architecture-011-validation.json](docs/architecture-011-validation.json)

### ADMM-NORM-REVERSE

norm_sub_rev与map_sub直接恢复反向差的范数相等；没有ADMM或Complete参数。

Exact sourcebinders retained;generic29/35 noFD/ADMM andbothComplete,34noComplete,ADMMSetting/FD untouched. Only source19mapped;not24to14;5logicalresources separated.

实现提交：`3b1a6089fccf9025eb493f50e44a76a5091edbef`；状态：`accepted`。

证据：[architecture-011-validation.json](docs/architecture-011-validation.json)

### ADMM-AFFINE-QUADRATIC-GRADIENT

复用已接受leastSquares的零偏移与一般残差特化，保留原Complete和ADMM来源参数，不计已有公共定理再次新增。

Exact sourcebinders retained;generic29/35 noFD/ADMM andbothComplete,34noComplete,ADMMSetting/FD untouched. Only source19mapped;not24to14;5logicalresources separated.

实现提交：`3b1a6089fccf9025eb493f50e44a76a5091edbef`；状态：`accepted`。

证据：[architecture-011-validation.json](docs/architecture-011-validation.json)

### ADMM-SMOOTH-SUBGRADIENT

三具体单点集复用连续对偶凸可微singleton与已接受向量/Riesz桥。来源有限维实例提供完备性；公共核心不增加完备假设。

Exact sourcebinders retained;generic29/35 noFD/ADMM andbothComplete,34noComplete,ADMMSetting/FD untouched. Only source19mapped;not24to14;5logicalresources separated.

实现提交：`3b1a6089fccf9025eb493f50e44a76a5091edbef`；状态：`accepted`。

证据：[architecture-011-validation.json](docs/architecture-011-validation.json)

### ADMM-FIRST-BLOCK-SUBGRADIENT

连续对偶sumrule和三个singleton计算共同恢复第一块的完整次梯度分解；43映射sum+singleton，不能仅记等式对称。此批尚不使用轨道更新。

Exact sourcebinders retained;generic29/35 noFD/ADMM andbothComplete,34noComplete,ADMMSetting/FD untouched. Only source19mapped;not24to14;5logicalresources separated.

实现提交：`3b1a6089fccf9025eb493f50e44a76a5091edbef`；状态：`accepted`。

证据：[architecture-011-validation.json](docs/architecture-011-validation.json)

## 数据定义整理（已记录的批次，另于定理计数）

| 单元 | 原定义数 | 新公共定义 | 既有公共定义 | 来源适配定义 | 数学对应 |
| --- | ---: | --- | --- | --- | --- |
| BANACH-SUPPORT-DATA | 4 | `subdifferentialWithinAt` | — | — | One seminormed continuous-dual within support set; preserve domain-exterior base points and empty domains. Membership and Normed univ bridge are additional public helpers. |
| BANACH-EPI-DATA | 1 | — | — | `OptlibRecovery.Banach.Epi` | Source epigraph is the literal mathematical set, with identical body in source adapter only; no parallel public alias. |
| SG-VECTOR-DATA | 2 | — | `euclideanSubdifferentialAt` | — | Original4 predicates/sets transport to existing global vector view or one new within Riesz-preimage view, without completeness. |
| SG-VECTOR-DATA | 2 | `euclideanSubdifferentialWithinAt` | — | — | Original4 predicates/sets transport to existing global vector view or one new within Riesz-preimage view, without completeness. |
| PROX-REAL-DATA | 2 | — | `prox` | — | Two real proximal predicate/set definitions reuse the existing EReal prox owner through an exact real-valued objective bridge. |
| PROX-CHOICE-GENERIC | 1 | — | — | `OptlibRecovery.ProxFinal.prox_point` | Retain the exact noncanonical Classical.choose source body as a source adapter; no new public mathematical selector. |
| PROX-CHOICE-SPECIALIZED | 2 | — | — | `OptlibRecovery.ProxFinal.prox_point_c`, `OptlibRecovery.ProxFinal.prox_point_c'` | Retain exact source choice bodies and restored existence witnesses, then certify canonical proximal membership. No arbitrary equality between different selectors or extra uniqueness assumptions. |
| MINIMA-STRICT-QUASI-DATA | 1 | `StrictQuasiconvexOn` | — | — | Original strict-below-max predicate becomes a domain-aware strict quasiconvexity definition, not strict convexity. No density in definition; scalar only ordered semiring and action, value only linear order. |
| ADMM-SUBPROBLEM-CONTRACT | 1 | — | — | `OptlibRecovery.ADMMScheme.Admm_sub_Isunique` | Originalweakunique predicate isalwaysTrue; retain exactsourcebody/proofindex andsemanticboundary, no publicuniquenessowner. |
| ADMM-LAGRANGIAN | 1 | `augmentedLagrangian` | — | — | Genericcontinuousdual augmentedobjective ofarbitraryprimalX andresidual into seminormedF, noFiniteDim/Inner/convexity/penaltypositivity. Sourcethree-tuple rightassociation andRieszforward recoveredexactly. |
| CONIC-REPRESENTATION | 3 | — | `Set.Ici`, `Subtype.val`, `PointedCone.hull` | — | 三个原定义逐项打印体保留于来源层；数学使用canonicalIci0、Subtype.val、PointedCone.hull，NNReal有限系数桥保全零锥和重复向量，不新增公共定义。 |
| CLOSED-REPRESENTATION | 2 | — | `Set.Ici`, `PointedCone.hull` | — | 全保留两个source raw函数体及canonical系数像等式，不新增公开定义；按固定mathlib提供方pin与SHA记录。 |
| FRECHET-RESIDUAL-DATA | 1 | — | — | `OptlibRecovery.Frechet.differential_fun` | Exact original EReal quotient residual retained only in source adapter. |
| FRECHET-LOCAL-SUPPORT-DATA | 1 | `frechetSubdifferentialAt`, `euclideanFrechetSubdifferentialAt` | — | — | Two new public definitions:continuous-dual epsilon local support and vector preimage;source exact liminf definition preserved and separately proved equivalent. |
| VECTOR-LIMITING-DATA | 1 | `euclideanLimitingSubdifferentialAt` | — | — | Original vector limiting becomes explicit public vector construction,with value convergence;old forall/Tendsto placement preserved in adapter andproved equivalent. |
| VECTOR-DOMAIN-CRITICAL-DATA | 2 | — | — | `OptlibRecovery.Frechet.active_domain`, `OptlibRecovery.Frechet.critial_point` | Source domain/critical set builders retained,including original spelling;no public aliases introduced. |
| KL-FRECHET-VALUE-GRAPH-DATA | 1 | — | — | `OptlibRecovery.KL.limsubdifferential_Graph` | KLfoundation keeps exactFrechet/value/limiting graph source data,adds one public noComplete value-matched closure iff.666 uses canonical closedclosure membership with explicit value convergence,not unconditionalordinary closedgraph.673/675 use derivative/ENNReal conversion,676679 share generalorder multiplication evenat infinity,680 originalconstantpredicate data retained,681 canonicalsingleton image. No publicparallelgraphdefs/helpers. Originalapos andallfulltypes retained. |
| KL-LIMITING-GRAPH-DATA | 1 | — | — | `OptlibRecovery.KL.subdifferential_Graph` | KLfoundation keeps exactFrechet/value/limiting graph source data,adds one public noComplete value-matched closure iff.666 uses canonical closedclosure membership with explicit value convergence,not unconditionalordinary closedgraph.673/675 use derivative/ENNReal conversion,676679 share generalorder multiplication evenat infinity,680 originalconstantpredicate data retained,681 canonicalsingleton image. No publicparallelgraphdefs/helpers. Originalapos andallfulltypes retained. |
| KL-CONSTANT-PREDICATE | 1 | — | — | `OptlibRecovery.KL.is_constant_on` | KLfoundation keeps exactFrechet/value/limiting graph source data,adds one public noComplete value-matched closure iff.666 uses canonical closedclosure membership with explicit value convergence,not unconditionalordinary closedgraph.673/675 use derivative/ENNReal conversion,676679 share generalorder multiplication evenat infinity,680 originalconstantpredicate data retained,681 canonicalsingleton image. No publicparallelgraphdefs/helpers. Originalapos andallfulltypes retained. |
| KL-DESINGULARIZER-DATA | 1 | `IsKLDesingularizer` | — | — | Originalfive-fieldKLdesingularizer predicate abstracted topublicProp witharbitraryradius;η>0 remainsKLneighborhood obligation. Positivity followscanonical strictMonoOn_of_deriv_pos with0endpoint continuity andC1onIoo;linearconstructor permitsanypositive slope andindependentradius.Original667bodykeptwithrflsetbridge,668strictpositivitydespiteoldname,674specificc/2 recovered.1definition2primarytheorems0helpers. |
| KL-POINT-REPARAMETER-DATA | 1 | — | — | `OptlibRecovery.KL.KL_point_with_reparameter` | 670abstracted asTopologicalSpace scalarobjective/ENNReal slopeKL withpositive radius,neighborhood,truefivefielddesingularizerandstrictvalueband;no finite slope oractive-domain restriction added.669fixedφrealtoReal+domain,671globaldomainpredicate,672fixedφreparameterizedobjectiveslope all exactsource-onlydata,not conflated.677 uses complementball ofclosedFrechetvaluejetclosure (not ordinarygraph),retainingnormu-x+normfu-fx.678 linearφ,c/2bandandcanonicalENNReal multiplication allowempty subdiff/∞.NoComplete/Convex/fcontinuous/Proper.1publicdef2primary0helpers. |
| KL-POINT-DATA | 1 | `HasKLAt` | — | — | 670abstracted asTopologicalSpace scalarobjective/ENNReal slopeKL withpositive radius,neighborhood,truefivefielddesingularizerandstrictvalueband;no finite slope oractive-domain restriction added.669fixedφrealtoReal+domain,671globaldomainpredicate,672fixedφreparameterizedobjectiveslope all exactsource-onlydata,not conflated.677 uses complementball ofclosedFrechetvaluejetclosure (not ordinarygraph),retainingnormu-x+normfu-fx.678 linearφ,c/2bandandcanonicalENNReal multiplication allowempty subdiff/∞.NoComplete/Convex/fcontinuous/Proper.1publicdef2primary0helpers. |
| KL-FUNCTION-DATA | 1 | — | — | `OptlibRecovery.KL.KL_function` | 670abstracted asTopologicalSpace scalarobjective/ENNReal slopeKL withpositive radius,neighborhood,truefivefielddesingularizerandstrictvalueband;no finite slope oractive-domain restriction added.669fixedφrealtoReal+domain,671globaldomainpredicate,672fixedφreparameterizedobjectiveslope all exactsource-onlydata,not conflated.677 uses complementball ofclosedFrechetvaluejetclosure (not ordinarygraph),retainingnormu-x+normfu-fx.678 linearφ,c/2bandandcanonicalENNReal multiplication allowempty subdiff/∞.NoComplete/Convex/fcontinuous/Proper.1publicdef2primary0helpers. |
| KL-REGULARIZED-DATA | 1 | — | — | `OptlibRecovery.KL.KL_property_with_regularization` | 670abstracted asTopologicalSpace scalarobjective/ENNReal slopeKL withpositive radius,neighborhood,truefivefielddesingularizerandstrictvalueband;no finite slope oractive-domain restriction added.669fixedφrealtoReal+domain,671globaldomainpredicate,672fixedφreparameterizedobjectiveslope all exactsource-onlydata,not conflated.677 uses complementball ofclosedFrechetvaluejetclosure (not ordinarygraph),retainingnormu-x+normfu-fx.678 linearφ,c/2bandandcanonicalENNReal multiplication allowempty subdiff/∞.NoComplete/Convex/fcontinuous/Proper.1publicdef2primary0helpers. |
| L1-SPACE-DATA | 1 | — | — | `OptlibRecovery.L1.l₁` | L1threeconcretedata l1/f/σ retainedsource-only,originalfinBasis choiceandbasisnormweights unchanged. ModernPiLp=WithLp wrapping uses toLp/ofLp inverse certificates,pointwisef andsingle bridge;689originalPiLp-valuedlambda translated bytoLp bijection,not weakenedtojustcoordinates.8props canonicalbasis/coordinate/L1norm/injectivity,687688689 sharebasisaction.693splits independentpurealgebra finite signed-combination (noNormed/Inner/finiteDim) fromweightedballrecovery usingoriginalnormcoordinates/sum_repr/convexHull_add. Nonemptyindices/oldhn≠0 mandatoryfor693;allotherdata/injectivity allowFin0.1newprimary0helpers/defs. |
| L1-WEIGHTED-BASIS-DATA | 2 | — | — | `OptlibRecovery.L1.f`, `OptlibRecovery.L1.σ` | L1threeconcretedata l1/f/σ retainedsource-only,originalfinBasis choiceandbasisnormweights unchanged. ModernPiLp=WithLp wrapping uses toLp/ofLp inverse certificates,pointwisef andsingle bridge;689originalPiLp-valuedlambda translated bytoLp bijection,not weakenedtojustcoordinates.8props canonicalbasis/coordinate/L1norm/injectivity,687688689 sharebasisaction.693splits independentpurealgebra finite signed-combination (noNormed/Inner/finiteDim) fromweightedballrecovery usingoriginalnormcoordinates/sum_repr/convexHull_add. Nonemptyindices/oldhn≠0 mandatoryfor693;allotherdata/injectivity allowFin0.1newprimary0helpers/defs. |
| CNSTR-PROBLEM-DATA | 7 | — | — | `OptlibRecovery.Constrained.Constrained_OptimizationProblem.FeasPoint`, `OptlibRecovery.Constrained.Constrained_OptimizationProblem.FeasSet`, `OptlibRecovery.Constrained.Constrained_OptimizationProblem.Global_Minimum`, `OptlibRecovery.Constrained.Constrained_OptimizationProblem.Global_Maximum`, `OptlibRecovery.Constrained.Constrained_OptimizationProblem.Local_Minimum`, `OptlibRecovery.Constrained.Constrained_OptimizationProblem.Local_Maximum`, `OptlibRecovery.Constrained.Constrained_OptimizationProblem.Strict_Local_Minimum` | 保留问题五字段及全Nat族，不丢弃有限索引集外值；可行性/全局局部极值直接用canonical谓词，并保留显式feasible。原Strict_Local_Minimum不等式实际严格最大，保真记录与负平方例验证。 |
| CNSTR-ACTIVE-DATA | 3 | — | — | `OptlibRecovery.Constrained.Constrained_OptimizationProblem.active_set`, `OptlibRecovery.Constrained.Constrained_OptimizationProblem.linearized_feasible_directions`, `OptlibRecovery.Constrained.Constrained_OptimizationProblem.LICQ` | 保留active_set/梯度线性化方向/LICQ精确数据；等式梯度双符号与活动不等式非负方向对应dualcone，不加入可行性或正则假设。 |
| CNSTR-LAGRANGE-DATA | 1 | — | — | `OptlibRecovery.Constrained.Constrained_OptimizationProblem.Lagrange_function` | 原f−Σλh−Σμc保留，任意实乘子经Sum索引重编号和两族负残差与既有lagrangian完全相等，无乘子正性假设。 |
| CNSTR-AFFINE-DATA | 2 | — | — | `OptlibRecovery.Constrained.Constrained_OptimizationProblem.IsLinear`, `OptlibRecovery.Constrained.Constrained_OptimizationProblem.LinearCQ` | 原IsLinear实际为内积向量仿射表示，允许常数项；无Complete时不等同任意连续对偶。LinearCQ原活动索引规格保持。 |
| DUAL-DATA | 4 | — | — | `OptlibRecovery.Constrained.Constrained_OptimizationProblem.dual_objective`, `OptlibRecovery.Constrained.Constrained_OptimizationProblem.dual_problem`, `OptlibRecovery.Constrained.Constrained_OptimizationProblem.inf_value`, `OptlibRecovery.Constrained.Constrained_OptimizationProblem.sup_value` | 四原定义体保真：q的双iInf、仅排除bottom的dual domain与toReal目标、原双image inf/sup。q经既有符号与枚举桥接canonical定义；空域qtop仍在dual domain，不强行同一dualFunction。 |
| DUAL-KKT-DATA | 1 | — | — | `OptlibRecovery.Constrained.Constrained_OptimizationProblem.KKT_point` | KKT原定义体/全部实例保真，只有默认gradient零、可行性、非负乘子和逐项互补，没有隐含Differentiable。 |
| ADMM-FOUNDATION-DATA | 9 | — | — | `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.e₁`, `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.e₂`, `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.ey`, `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.u`, `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.v`, `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.Ψ`, `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.Φ`, `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.υ`, `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.M` | 保留指定KKT结构和空Type Setting以及9个原error/potential数据体；u用Nat.sub到0，v含0，M保留natPred。仅来源数据，不新增packed公共算法类。 原class/structure另由data audit保留，不混入def统计。 |

这里只统计明确登记的数据迁移批次；全部定义、class与instance仍由来源总账本追踪。


## 数据结构归一化（另于定理计数）

| 来源 | 原data/Prop | 归一化data/Prop | 消去定义等式 | 完整恢复 | 状态 |
| --- | ---: | ---: | ---: | --- | --- |
| OPTLIB-0318 | 8/9 | 3/4 | 5 | `OptlibRecovery.LassoData.fixedDataEquiv` | merged |

真Equiv消去由A/b/μ唯一确定的f/h/f′/L/t及其5等式，原μpos/Aneq与3自由数据/4约束保留；这是数据归一化，不是删除定理。

## 后续统一统计口径

- 每批记录原结论 ID、公共接口完整限定名与文件、目标提交、归并/拆分理由和逐项恢复证据。
- 原 theorem 和 lemma 都计入原结论；定义、实例、class 与 structure 保留在总账本中另计。
- 多个来源共享一个目标只算一个目标；跨批次累计也去重。单个来源拆成多个目标必须完整列出，不以少计辅助引理制造压缩。
- 一对一、多对一、一对多、多对多按来源—目标关联图的连通组分别计数。出现多对多关联、拆分或增加公共辅助定理时不直接给出总体压缩率；私有辅助证明与公开辅助定理分开报告。
- 多对一参与原项数与减少入口数不同：2 条合成 1 条，是 1 组、2 条参与、减少 1 个入口。
- 优先记录统一对象/假设、合理抽象和消费者复用；不设置减少 theorem 数的硬指标。必要拆分即使增加公共定理，也可以是有效整合。
- 实现统计要求四项技术 gate；最终验收仍按五项来源 gate 和子单元验收计算，统计脚本不会提升任何状态。

来源：[逐项账本](MERGE_LIST.md)、[入库单元](MERGE_UNITS.md)、[归并解释与接口分类](docs/merge-effects.json)、[可机读统计](docs/merge-statistics.json)。

在仓库根目录运行 `python3 experiment/optlib-merge/tools/merge_list.py`，同时重生成三份清单。
