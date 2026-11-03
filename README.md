# ReasLib

English | [简体中文](README.zh-CN.md)

Formalizing a textbook produces checked proofs, but its declarations often remain tied to local notation, assumptions, and representations. ReasLib develops a shared Lean library from existing formalizations: reusable interfaces retain a connection to their source specifications and proofs. The library also includes mathematical modules from the Lean formalization of the [Stacks Project](https://github.com/optpku/stacks).

Two related tools support this direction:

| Tool | Role |
|---|---|
| [Quokka](https://quokka.reaslab.io) | Automatically formalizes mathematical textbooks and research papers into Lean projects. |
| [LIFT](https://github.com/wl-ma/LIFT) | Develops reusable Lean interfaces from formalized mathematics, coupling library integration with recovery of source specifications. |

ReasLib hosts the evolving shared library. Textbook inputs include [ReasBook](https://github.com/optpku/ReasBook).

[Books](#books) · [Library modules](#library-modules) · [Provenance](#provenance) · [Contributing](#contributing) · [Contributors](#contributors) · [License](#license)

| Current snapshot | Status |
|---|---|
| Toolchain | Lean **4.32.0**, pinned mathlib revision |
| Textbook source trees | **3 books** in `Books/` |
| Shared library | **26,103 Lean modules** in `ReasLib/` |
| Stacks source correspondence | **20,812 files** in `stacks_project/` |
| Library entry | `import ReasLib` |

## Branches and proof completeness

- **`main`** contains the library after removing unfinished declarations and the related declarations or commands needed to keep it compilable. The retained declarations do not depend on `sorryAx`.
- **[`with-incomplete-proofs`](https://github.com/optpku/ReasLib/tree/with-incomplete-proofs)** preserves the complete pre-cleanup `main` snapshot at `8121960193199c95d22bb99d6c0af80710485173`, including its unfinished proofs.

The module layout and source provenance are retained on `main`; some modules contain only the completed subset of their original declarations. File counts describe repository modules, not counts of completed theorems or complete coverage of the original texts.

## Books

Browse the integrated textbook source trees alongside the pinned upstream inputs. The integrated copies include later changes and are not necessarily identical to the original inputs.

| Book | Author / edition year | Resources |
|---|---|---|
| Introduction to Real Analysis, Volume I | Jiri Lebl, 2025 | [Integrated source](Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025) · [Upstream](https://github.com/optpku/ReasBook/tree/f9674e6420188b5921fdbff7917aaf0e10cfa8a0/ReasBook/Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025) |
| First-Order Methods in Optimization | Amir Beck, 2017 | [Integrated source](Books/FirstOrderMethodsOptimization_Beck_2017) · [Upstream](https://github.com/optpku/ReasBook/tree/f9674e6420188b5921fdbff7917aaf0e10cfa8a0/ReasBook/Books/FirstOrderMethodsOptimization_Beck_2017) |
| Analysis II | Terence Tao, 2022 | [Integrated source](Books/Analysis2_Tao_2022) · [Upstream](https://github.com/optpku/ReasBook/tree/f9674e6420188b5921fdbff7917aaf0e10cfa8a0/ReasBook/Books/Analysis2_Tao_2022) |

## Library modules

| Area | Content and Lean source |
|---|---|
| Calculus | [Mixed derivatives](ReasLib/Analysis/Calculus/Clairaut.lean) · [Iterated derivatives](ReasLib/Analysis/Calculus/IteratedDeriv.lean) · [Interval partitions and Darboux sums](ReasLib/Analysis/OneVariable/Darboux.lean) |
| Convex analysis | [Convex sets](ReasLib/Analysis/Convex/Set.lean) · [Segments](ReasLib/Analysis/Convex/Segment.lean) · [Cones](ReasLib/Analysis/Convex/Cone.lean) · [Intrinsic interiors](ReasLib/Analysis/Convex/IntrinsicInterior.lean) · [Fenchel conjugates](ReasLib/Analysis/Convex/Conjugate.lean) |
| Optimization | [Topic entry](ReasLib/Optimization.lean) · [Problems](ReasLib/Optimization/Problems/) · [Proximal mappings](ReasLib/Optimization/Proximal/) · [Algorithms](ReasLib/Optimization/Algorithms/) · [Applications](ReasLib/Optimization/Applications/) · [Guarantees and imports](docs/algorithms.md) |
| Matrices and quadratic functions | [Generalized diagonal matrices](ReasLib/LinearAlgebra/Matrix/Diag.lean) · [Positive-definite inner products](ReasLib/Analysis/Matrix/PosDef.lean) · [Quadratic-affine functions](ReasLib/Analysis/Matrix/QuadraticAffine.lean) · [Spectahedron](ReasLib/Geometry/Convex/Matrix/Spectahedron.lean) |
| Metric and normed spaces | [Contractions](ReasLib/Analysis/MetricSpace/Contraction.lean) · [Finite-dimensional ℓp norms](ReasLib/Analysis/Normed/Lp/PiLp.lean) · [Half-spaces](ReasLib/Analysis/InnerProductSpace/Halfspace.lean) |
| Order and real sequences | [Nonnegative orthant](ReasLib/Analysis/Order/NonnegativeOrthant.lean) · [Positive orthant](ReasLib/Analysis/Order/PositiveOrthant.lean) · [Liminf and limsup](ReasLib/Analysis/Order/LiminfLimsup.lean) · [Median sets](ReasLib/Order/Median.lean) |
| Measure theory | [Lebesgue measure](ReasLib/MeasureTheory/Lebesgue.lean) · [Measurable functions](ReasLib/MeasureTheory/MeasurableFunction.lean) |
| Topology | [Cocountable topology](ReasLib/Topology/Cocountable.lean) |
| Algebra and algebraic geometry | [Algebra](ReasLib/Algebra/) · [Ring theory](ReasLib/RingTheory/) · [Algebraic geometry](ReasLib/AlgebraicGeometry/) · [Category theory](ReasLib/CategoryTheory/) |
| Stacks source entries | [Chapter-organized source checks](stacks_project/) · [Attribution and source terms](ATTRIBUTION.md) |

Use the unified entry to import the library, or import an individual module to keep dependencies narrower:

```lean
import ReasLib
-- or: import ReasLib.Optimization
```

The [subdifferential guide](docs/subdifferential.md) describes selected interfaces. Files in `stacks_project/` connect library declarations to Stacks Project entries and include source-facing checks; they are distinct from the reusable modules in `ReasLib/`.

## Provenance

| Component | Pinned record |
|---|---|
| Textbook formalizations | [ReasBook](https://github.com/optpku/ReasBook), source revision [`f9674e6`](https://github.com/optpku/ReasBook/tree/f9674e6420188b5921fdbff7917aaf0e10cfa8a0) |
| Optimization integration | [Optlib](https://github.com/optsuite/optlib/tree/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3); see the [attribution notice](LICENSES/Optlib.NOTICE) |
| Stacks formalization | [optpku/stacks](https://github.com/optpku/stacks), source revision `15c3fe52db3ef9e5cbc00832ca517adb70910992` |
| Lean | [lean-toolchain](lean-toolchain): `leanprover/lean4:v4.32.0` |
| mathlib | `81a5d257c8e410db227a6665ed08f64fea08e997`, pinned in [lakefile.lean](lakefile.lean) |

Imported formalizations retain their source attribution and applicable notices. The Stacks Project text has separate terms described in [ATTRIBUTION.md](ATTRIBUTION.md); textbook authorship is separate from formalization and integration authorship.

## Contributing

See the [ReasLib contributing skill](CONTRIBUTING/SKILL.md) for the contribution workflow.

## Contributors

We thank the following people named in the repository's code-author headers and
source formalization records: Anqing Shen, Bohan Fang, Changyu Zou, Chenyi Li,
Fanghui Liu, Haodao Li, Hongjia Chen, Jason D. Lee, Jiedong Jiang, Junda Ying,
Michael Stoll, Min Cui, Naganori Yamaguchi, Pengfei Hao, Penghao Yu, Qiming Dai,
Qizheng Yin, Shengyang Xu, Shu Miao, Suwan Wu, Wanli Ma, Wanyi He, Xinyi Guo,
Yi Yuan, Yifan Bai, Yuanhe Zhang, Yunxi Duan, Yuqing Gao, Yuxuan Wu, Zaiwen Wen,
Zhiyan Wang, Zhipeng Cao, Zichen Wang and Ziyu Wang. Their contributions span
ReasLib and the upstream formalizations; individual credits and source-specific
roles are recorded in the Lean files and [ATTRIBUTION.md](ATTRIBUTION.md).

## License

ReasLib code is licensed under [Apache License 2.0](LICENSE). Imported material retains its applicable attribution and license terms; see [NOTICE](NOTICE), [ATTRIBUTION.md](ATTRIBUTION.md), and [LICENSES/](LICENSES/). The license applies to repository material and does not grant rights to the original textbooks.
