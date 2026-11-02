# ReasLib

English | [简体中文](README.zh-CN.md)

This version includes the [Optlib integration](OPTLIB_MERGE.md). See the [subdifferential API guide](docs/subdifferential.md) and [source provenance](docs/integration/optlib/README.md). Development evidence is retained in local archives. The three-book 300-item table below describes its historical batch.

Formalizing a textbook produces checked proofs, but its declarations often remain tied to local notation, assumptions, and representations. ReasLib develops a shared Lean library from these existing formalizations: reusable interfaces retain a traceable connection to their source specifications and proofs.

Two related tools support this direction:

| Tool | Role |
|---|---|
| [M2F](https://github.com/imathwy/M2F) | Formalizes mathematical literature. Its multibook branch provides the parallel integration workflow used in the current three-book experiment. |
| [LIFT](https://github.com/wl-ma/LIFT) | Develops reusable Lean interfaces from formalized mathematics, coupling library integration with recovery of source specifications. |

ReasLib hosts the evolving shared library. Independent textbook completion projects are maintained in [ReasLibSources](https://github.com/wl-ma/ReasLibSources); the current inputs come from [ReasBook](https://github.com/optpku/ReasBook).

[Books](#books) · [Library modules](#library-modules) · [Experiments](#experiments) · [Provenance](#provenance) · [Contributing](#contributing) · [License](#license)

| Current snapshot | Status |
|---|---|
| Toolchain | Lean **4.30.0**, pinned mathlib revision |
| Sources | **3 books**, 100 selected items per book |
| Shared library | [Browse mathematical modules](ReasLib/) |
| Latest acceptance | **300/300 items**; **400 dependency modules** independently recompiled |
| Accepted code | [`63f46bf`](https://github.com/wl-ma/ReasLib/commit/63f46bf6bfbc403c800e1faa5a1839b23e7cb774), 2026-10-14 |

Acceptance covers the selected items and their dependency closure. It does not certify complete textbook coverage or mean that 300 new shared theorems were added.

## Books

Book titles open the item index, including source declarations, integration decisions, and recorded final names. Source links distinguish the integrated copy from the pinned upstream input.

| Book | Author / edition year | Lean | Accepted items | Resources |
|---|---|---|---:|---|
| [Introduction to Real Analysis, Volume I](docs/books/lebl.md) | Jiri Lebl, 2025 | 4.30.0 | 100/100 | [Integrated source](Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025) · [Upstream](https://github.com/optpku/ReasBook/tree/f9674e6420188b5921fdbff7917aaf0e10cfa8a0/ReasBook/Books/IntroductiontoRealAnalysisVolumeI_JiriLebl_2025) |
| [First-Order Methods in Optimization](docs/books/beck.md) | Amir Beck, 2017 | 4.30.0 | 100/100 | [Integrated source](Books/FirstOrderMethodsOptimization_Beck_2017) · [Upstream](https://github.com/optpku/ReasBook/tree/f9674e6420188b5921fdbff7917aaf0e10cfa8a0/ReasBook/Books/FirstOrderMethodsOptimization_Beck_2017) |
| [Analysis II](docs/books/tao.md) | Terence Tao, 2022 | 4.30.0 | 100/100 | [Integrated source](Books/Analysis2_Tao_2022) · [Upstream](https://github.com/optpku/ReasBook/tree/f9674e6420188b5921fdbff7917aaf0e10cfa8a0/ReasBook/Books/Analysis2_Tao_2022) |

The source trees contain material beyond the selected batch. The independent Lebl formalization task is not included in these results.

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

The book indexes and [accepted item records](docs/three-book-experiment/items.json) connect source items to recorded integration decisions. Module counts describe files, not theorem counts or additions made by this batch.

Optimization content uses the `ReasLib.Optimization` module path. `import ReasLib.Optimization` exports the public mathematical interfaces; individual modules support smaller imports. Internal proof dependencies are imported by the modules that use them. General convex analysis, coercivity, function symmetry, special functions and scalar recurrences remain under `ReasLib.Analysis`. The former `Analysis/Optimization` directory has been migrated without compatibility modules. Declarations and proofs are retained; the [layout migration record](docs/integration/optimization-layout.json) maps former files to their current modules.

Optimization implementations distinguish iterations, descent estimates, rates and limit results. Proximal foundations and ADMM proofs are also split by role; see the [module guide](docs/algorithms.md) and [internal layout record](docs/integration/optimization-internal-layout.json). These changes preserve substantive declaration counts, mathematical statements and original proofs.

## Experiments

| Experiment | Result | Evidence |
|---|---|---|
| Initial two-book pilot | 4/4 items, revalidated at the end of the three-book batch | [Pilot record](docs/initial-pilot.md) |
| Three-book integration | 300/300 items; final independent audit passed | [Report](docs/three-book-experiment/report.md) · [Audit](docs/three-book-experiment/audit.json) · [Item index](docs/three-book-experiment/items.json) |

The independent audit covers **236 selected source files and 400 dependency modules**, checking **6,175 declarations, including 4,826 theorems**. It found no unfinished proofs, unregistered proof obligations, or axioms outside `propext`, `Classical.choice`, and `Quot.sound`.

Accepted decisions include retaining source declarations, reusing existing library results, and publishing reusable components. Full textbook coverage, item-by-item comparison with the original prose, independent semantic substitution review, and whole-repository regression remain separate work.

## Provenance

| Component | Pinned record |
|---|---|
| Textbook formalizations | [ReasBook](https://github.com/optpku/ReasBook), `v4.30.0` input at [`f9674e6`](https://github.com/optpku/ReasBook/tree/f9674e6420188b5921fdbff7917aaf0e10cfa8a0) |
| Integration engine | [M2F multibook branch](https://github.com/imathwy/M2F/tree/codex/reaslib-multibook-dashboard), recorded revision `96e20bd662787b8bb83776cc502fd44e8c3044cf` |
| Lean | [lean-toolchain](lean-toolchain): `leanprover/lean4:v4.30.0` |
| mathlib | `c5ea00351c28e24afc9f0f84379aa41082b1188f` |
| Batch identity | [Input digest and results](docs/three-book-experiment/summary.json) · [Source hashes and compilation evidence](docs/three-book-experiment/audit.json) |

We acknowledge the upstream formalization contributors. Imported proofs retain their provenance; integration work is recorded separately from the original formalization. The initial [provenance record](docs/provenance/pilot.json) describes the two-book pilot, while `docs/three-book-experiment/` records the later batch.

## Contributing

1. Reuse existing formalizations, complete missing content, and align the toolchain in the source project.
2. Register the source revision, item identifiers, and validation results; check for previous integrations.
3. Submit qualified inputs to the central scheduler for a subsequent batch.
4. Validate candidates against the current shared library before merging and recording acceptance evidence.

The current workflow supports parallel books within one scheduler. Independent schedulers on different machines do not yet share a queue automatically.

## License

ReasLib is licensed under [Apache License 2.0](LICENSE), following ReasBook. Imported formalizations retain their upstream attribution and applicable notices; the original source license is preserved in [LICENSES/ReasBook.LICENSE](LICENSES/ReasBook.LICENSE). The license applies to repository material and does not grant rights to the original textbooks. See [NOTICE](NOTICE) for provenance acknowledgments.


## Isolated stacks integration (Lean 4.32.0)

This candidate combines the existing ReasLib public modules with
optpku/stacks at 15c3fe52db3ef9e5cbc00832ca517adb70910992.
Lean and mathlib are pinned to 4.32.0. Existing unfinished proofs in stacks
are retained and must not be interpreted as fully verified mathematics.

Import individual ReasLib modules for normal use. ReasLibStacks is the
combined umbrella for the original public ReasLib and stacks library.
The stacks_project modules retain source-facing references and tags.
Original attribution and licensing are retained; the source README and
license are also available under docs/stacks/.

Compilation status is recorded separately; this branch is not a main release.
