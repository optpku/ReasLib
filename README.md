# ReasLib

ReasLib brings together formal mathematics from independent Lean libraries,
textbook formalizations, and research projects. Built on mathlib, it organizes
reusable definitions and theorems into a single Lean 4 library that other
projects can import by subject.

## Lean versions

Choose the branch that matches your project's Lean toolchain.

| Lean version | ReasLib branch | Pinned mathlib revision |
| --- | --- | --- |
| **[4.35.0](lean-toolchain)** | [`lean-4.35`](https://github.com/optpku/ReasLib/tree/lean-4.35) (this branch) | [`56a005855e`](https://github.com/leanprover-community/mathlib4/commit/56a005855ea17e0b0958f73ec801ae140b0a1679) |
| [4.32.0](https://github.com/optpku/ReasLib/blob/main/lean-toolchain) | [`main`](https://github.com/optpku/ReasLib/tree/main) (default) | [`81a5d257c8`](https://github.com/leanprover-community/mathlib4/commit/81a5d257c8e410db227a6665ed08f64fea08e997) |

The `lean-4.35` branch integrates the [Riemann hypothesis](ReasLib/NumberTheory/LSeries/RiemannHypothesis.lean),
[Poincaré conjecture](ReasLib/Geometry/DifferentialGeometry/Topology/ThreeManifold/Poincare.lean),
and [StacksCore](docs/StacksCore.tsv) into the same library.
The [Lake manifest](lake-manifest.json) pins all dependencies for this branch.

## Motivation

A useful result often lives inside a development organized around a particular
book or paper. Grouping related results by subject makes them easier to find
and reuse across projects. For example, a proof about gradient descent can
import the descent estimates it needs directly from the optimization modules.

## Organization

ReasLib is one theorem library. The source tree under `ReasLib/` is organized by
mathematical subject, with definitions, theorems, examples, and counterexamples
kept in the subject where they belong.

- Top-level directories represent mathematical areas such as `Algebra`,
  `AlgebraicGeometry`, `Analysis`, `Geometry`, `NumberTheory`, `Optimization`,
  and `Topology`.
- Each top-level subject has a subject entry point such as
  `ReasLib.Algebra`, `ReasLib.Analysis`, or `ReasLib.Topology`. The nested
  modules remain available for more focused imports.
- Examples remain alongside the concepts they illustrate. A project can import
  the relevant example module directly when it is useful for exposition or
  experimentation.
- Counterexamples remain alongside the statements they qualify. Selected
  counterexamples are part of the mathematical record and are useful for
  documenting hypotheses and preventing overgeneralization.
- Files whose `Tests` name refers to formalized mathematical results remain in
  their subject directory. Build and regression checks belong under `scripts/`
  and are kept separate from the theorem modules.

The [root module](ReasLib.lean) imports 31 subject and support entries.
For example, `import ReasLib.NumberTheory` exposes the number theory library,
and `import ReasLib.Geometry` exposes the geometry library. Import an
individual file when working on a smaller set of results.

To update an older import, see the [migration guide](docs/ModuleConsolidation.md).
For example, run `python3 scripts/resolve_import.py ReasLib.Algebra.Algebra.Pi`
to print the replacement import. Add `--paths` for source paths.

## Library at a glance

These counts cover `ReasLib.lean` and `ReasLib/` on `lean-4.35` as of
2026-12-20. They exclude external dependencies such as mathlib. Declaration
counts include explicit private declarations and exclude generated helpers
and anonymous examples.

| Lean source inventory | Count |
| --- | ---: |
| Modules | 34,892 |
| All Lean source lines | 8,309,888 |
| Source lines excluding blanks and comment-only lines | 6,906,548 |
| Theorems and lemmas | 236,389 |
| Lines occupied by theorem and lemma statements and proofs | 5,578,351 |
| Definitions, abbreviations, opaque declarations, structures, classes, and inductive types | 86,590 |
| Instances | 16,614 |
| Total source declarations | 339,593 |

The [subject inventory](docs/LibraryInventory.md) explains the counting method
and gives a breakdown by mathematical branch.

## Selected formalizations

**Riemann hypothesis and Dirichlet L-functions.** The formalization covers
the real parts of nontrivial zeros of the Riemann zeta function and
Dirichlet L-functions, including the case of primitive characters.
[Lean source](ReasLib/NumberTheory/LSeries/RiemannHypothesis.lean)

Backlund and Kadiri share the [zero-counting lemmas](ReasLib/NumberTheory/LSeries/ZetaZeroCounting.lean).
The functional equation gives `riemannZeta.N'_zero_eq_N` independently of RH.
The [critical-line application](ReasLib/NumberTheory/LSeries/CriticalLineApplications.lean)
then specializes the Dirichlet result to the trivial character modulo one.
For every height $T$, the count `riemannZeta.N' σ T` in the open strip
$\sigma < \Re(s) < 1$ equals `riemannZeta.N T` when $\sigma < 1/2$ and
vanishes when $\sigma \ge 1/2$.

**Poincaré conjecture.** The library includes both the topological and smooth
versions in dimension three, with proofs drawing on Ricci flow and surgery.
[Lean source](ReasLib/Geometry/DifferentialGeometry/Topology/ThreeManifold/Poincare.lean)

**Shared analysis.** The [Frobenius norm identities](ReasLib/Analysis/Matrix/FrobeniusTrace.lean)
used in discrete series estimates also give an isometry for orthogonal
changes of basis in the Hamilton–Ivey distance estimate. The same
[dense product lemma](ReasLib/Topology/DenseRange/Pointwise.lean) extends
identities from smooth test functions in the Dirichlet form construction
and from rational matrices in strong approximation.

One [Gaussian normalization](ReasLib/Analysis/SpecialFunctions/Gaussian/Product.lean)
feeds Perelman's shrinker mass calculation, the matrix integrals used in the
Riemann hypothesis proof, and the planar heat kernel in fluid mechanics.
The [spectral comparison lemmas](ReasLib/Analysis/Matrix/OrderedSpectrum.lean)
apply to both real symmetric and complex Hermitian matrices.

**Stacks Project and StacksCore.** The integration covers 445 modules from
[StacksCore](https://github.com/AxiomMath/Stacks/tree/c496df0d9beea9deaeabcea8492605f9a0a2313b/StacksCore).
The results live in their mathematical subjects. For example, the
[filtration definitions](ReasLib/CategoryTheory/Filtration/Basic.lean)
and [strict morphisms](ReasLib/CategoryTheory/Filtration/Strict.lean)
belong to category theory. [Stacks tags](ReasLib/Tactic/StacksAttribute.lean)
link declarations to the mathematical source. Look up a module in the
[file index](docs/StacksCore.tsv) or run `python3 scripts/resolve_import.py --tag 000C`
to find a declaration and the file that registers its tag. See the
[tag index](docs/StacksTags.tsv) and the
[attribution record](ATTRIBUTION.md#stacks-project-and-stackscore) for source details.

**Sendov’s conjecture.** For a polynomial of degree at least two whose roots
all lie in the closed unit disk, each root lies within distance one of a
zero of the derivative. [Lean source](ReasLib/Analysis/Polynomial/Sendov.lean)

**Navier–Stokes equations.** The `lean-4.35` branch includes
formalizations of universal computation and velocity-field detection in
forced three-dimensional incompressible flows. [Lean source](ReasLib/Analysis/FluidMechanics/NavierStokes)

### Optimization and machine learning

- **Integer programming.** Finite convergence of the linear Lovász–Schrijver
  hierarchy to the 0–1 hull, and the existence of a cutting-stock optimum that
  meets demand exactly. [Lovász–Schrijver convergence](ReasLib/Optimization/IntegerProgramming/LovaszSchrijver/Convergence.lean) · [Cutting stock](ReasLib/Optimization/IntegerProgramming/CuttingStockOptimality.lean)
- **Statistical learning.** High-probability prediction error bounds for
  least-squares regression with Gaussian noise, in terms of the design matrix
  rank. [Lean source](ReasLib/StatisticalLearning/LeastSquares/LinearRegression/MinimaxRate.lean)
- **Reinforcement learning.** Almost-sure convergence of linear temporal-difference
  learning with independent or Markov samples. [Lean source](ReasLib/Probability/ReinforcementLearning/Algorithm/LinearTD.lean)

### Examples and counterexamples

These results illustrate where a hypothesis matters. Each link goes to the
module containing the construction and its proof.

| Subject | Result |
| --- | --- |
| Differential calculus | [A function is Gâteaux differentiable at the origin but has no Fréchet derivative there.](ReasLib/Analysis/Calculus/Gateaux/Counterexample.lean) |
| Integration | [A sequence converges pointwise to zero on the unit interval while its integrals converge to one half.](ReasLib/MeasureTheory/Integral/UniformLimitExamples.lean) |
| Integer programming | [An irrational constraint matrix can give a nonpolyhedral mixed-integer hull.](ReasLib/Optimization/IntegerProgramming/MixedIntegerHull/Counterexamples.lean) |
| Probability | [Enlarging the conditioning σ-algebra can destroy conditional independence.](ReasLib/Probability/Independence/ConditionalCounterexample.lean) |
| Markov chains | [A random walk with resets is null recurrent for a particular choice of transition probabilities.](ReasLib/Probability/RandomWalk/ResetExamples.lean) |

## Mathematical coverage

The eight largest subjects by theorem and lemma count are shown below.
Each bar gives the subject's share of its column total. The
[full inventory](docs/LibraryInventory.md#by-subject) lists all 31 entries.

![Geometry contains 51.3% of the theorems and lemmas and 50.9% of the modules. Algebraic geometry contains 1.9% of the theorems and lemmas and 8.9% of the modules.](assets/reaslib-coverage.svg)

Each link opens a subject entry point with its list of imports.
[Browse all source directories](ReasLib/)

| Entry point | Representative topics |
| --- | --- |
| [Algebra](ReasLib/Algebra.lean) | Modules, homological algebra, and derived categories |
| [Algebraic geometry](ReasLib/AlgebraicGeometry.lean) | Schemes, algebraic spaces, and algebraic stacks |
| [Category theory](ReasLib/CategoryTheory.lean) | Sites, sheaves, localization, and categorical limits |
| [Ring theory](ReasLib/RingTheory.lean) | Localization of rings, graded algebras, and catenarity |
| [Field theory](ReasLib/FieldTheory.lean) | Galois theory and integral closures |
| [Group theory](ReasLib/GroupTheory.lean) | Free groups, Nielsen transformations, and Schreier's rank formula |
| [Linear algebra](ReasLib/LinearAlgebra.lean) | Matrix rank and spectral estimates |
| [Representation theory](ReasLib/RepresentationTheory.lean) | Group homology and cohomology, discrete series, and Weil representations |
| [Number theory](ReasLib/NumberTheory.lean) | Heights, Hecke operators, the Riemann zeta function, and Dirichlet L-functions |
| [Topology](ReasLib/Topology.lean) | Compactness, compactification, and covering spaces |
| [Geometry](ReasLib/Geometry.lean) | Riemannian curvature, Ricci flow, surgery, and the Poincaré conjecture |
| [Algebraic topology](ReasLib/AlgebraicTopology.lean) | Simplicial sets and homotopy |
| [Analysis](ReasLib/Analysis.lean) | Real analysis, convexity, and differentiability |
| [Functional analysis](ReasLib/FunctionalAnalysis.lean) | Sequence spaces and their duals |
| [Measure theory](ReasLib/MeasureTheory.lean) | Measurable functions and integration |
| [Dynamics](ReasLib/Dynamics.lean) | Birkhoff sums, equidistribution, and mixing |
| [Probability](ReasLib/Probability.lean) | Conditional distributions, sampling, and temporal-difference learning |
| [Statistical learning](ReasLib/StatisticalLearning.lean) | Least-squares regression, covering bounds, and minimax rates |
| [Optimization](ReasLib/Optimization.lean) | Integer programming, gradient descent, proximal methods, and quasi-Newton methods |
| [Combinatorics](ReasLib/Combinatorics.lean) | Quiver paths, clutters, and Steiner triple systems |
| [Computability](ReasLib/Computability.lean) | Register machines and primitive recursion |
| [Computational complexity](ReasLib/Complexity.lean) | Decision problems and mixed-integer feasibility |
| [Information theory](ReasLib/InformationTheory.lean) | Entropy, source coding, and rational encodings |
| [Logic](ReasLib/Logic.lean) | Relations, fixed points, and function iteration |
| [Model theory](ReasLib/ModelTheory.lean) | Definability and quantifier elimination |
| [Order theory](ReasLib/Order.lean) | Complete lattices, bounds, and finite suprema |
| [Sets](ReasLib/Set.lean) | Set families, partitions, and countable unions |
| [Set theory](ReasLib/SetTheory.lean) | Cardinals and cofinality |
| [Data types](ReasLib/Data.lean) | Countability and extended nonnegative real numbers |
| [Lean support](ReasLib/Lean.lean) | References to private declarations by name |
| [Tactic support](ReasLib/Tactic.lean) | Stacks, EGA, and SGA reference tags |

## Search ReasLib

Use a mathematical statement to find its Lean formalization, or search for
a known declaration by name.
You can also [open ReasLib Search in your browser](https://atlas.reaslab.io/search.html?source=reaslib)

This semantic search takes a gradient descent theorem statement as input.

```sh
curl --fail-with-body --silent --show-error --max-time 30 \
  https://atlas.reaslab.io/api/v1/search/reaslib/search \
  -H 'Content-Type: application/json' \
  --data '{
    "query": ["Let f be differentiable on a real Hilbert space with L-Lipschitz gradient, where L > 0. Then f(x - (1/L) * grad f(x)) <= f(x) - ||grad f(x)||^2 / (2*L) for every x."],
    "num_results": 5,
    "mode": "semantic"
  }'
```

Each hit's `result` contains `module_name` and `name` as arrays. Join each
with dots for the import path and declaration name. Compare the returned
`type` with your statement and check the declaration in your pinned ReasLib
revision. A matching Lean declaration for this statement is below.

```lean
import ReasLib.Optimization.Algorithms.GradientDescent.Descent

#check gradient_step_value_descent_of_lipschitzGradient
```

<details>
<summary>HTTP request and response options</summary>

| Field | Meaning |
| --- | --- |
| `query` | An array of 1–8 nonempty search strings, each up to 2,000 characters. |
| `num_results` | Maximum hits per query, from 1 to 100. Defaults to 6. |
| `mode` | Use `semantic` (default) for mathematical statements and `keyword` for Lean names, theorem titles, or distinctive phrases. |

The HTTP response contains one ranked array per query, in input order. An
unmatched query has an empty array. When the first query has a match,
`[0][0].result` contains its highest-ranked declaration. Other fields include
`informal_statement` for the English statement, `doc_url` and `source_url`
for source links, and `source_commit` for the indexed revision.

</details>

<details>
<summary>Search with Python or LeanSearchClient</summary>

### ReasLib Python client

From the ReasLib checkout root, run the bundled Python 3 client.

```sh
python3 .agents/skills/reaslib-search/scripts/query.py \
  'Let f be differentiable on a real Hilbert space with L-Lipschitz gradient, where L > 0. Then f(x - (1/L) * grad f(x)) <= f(x) - ||grad f(x)||^2 / (2*L) for every x.' \
  --mode semantic --limit 5

python3 .agents/skills/reaslib-search/scripts/query.py \
  'gradient_step_value_descent_of_lipschitzGradient' --mode keyword --limit 5
```

The client returns the ranked arrays from the HTTP API. The full ReasAtlas
client also supports record lookup. From the ReasAtlas checkout root, run
`python3 reasatlas-query/scripts/query.py reaslib-search` with the query and
search options. Its response includes `data` and `links`. For a reproducible
lookup, open the hit's `record_url` when available or run the same client with
`detail --source reaslib` and the hit's `--id` and `--snapshot` values.

### From Lean

In a project with LeanSearchClient, set the endpoint in the environment that
launches Lean or the editor.

```sh
export LEANSEARCHCLIENT_LEANSEARCH_API_URL=https://atlas.reaslab.io/api/v1/search/reaslib/search
```

```lean
import LeanSearchClient

set_option leansearch.queries 5

#leansearch "Let f be differentiable on a real Hilbert space with L-Lipschitz gradient, where L > 0. Then f(x - (1/L) * grad f(x)) <= f(x) - ||grad f(x)||^2 / (2*L) for every x."
```

Agents can use the [ReasLib Search skill](.agents/skills/reaslib-search/SKILL.md)
to search and verify declarations against a local checkout.

</details>

## Build and import

For a new Lean 4.35 checkout, clone the versioned branch.

```sh
git clone --branch lean-4.35 --single-branch https://github.com/optpku/ReasLib.git
cd ReasLib
```

This checkout pins Lean and its dependencies in [lean-toolchain](lean-toolchain),
[lakefile.lean](lakefile.lean), and [lake-manifest.json](lake-manifest.json).
From the repository root, fetch the Mathlib cache and build the library.

```sh
lake exe cache get
lake build
```

During development, build a changed module and its dependencies first.
Lake reuses unchanged build artifacts on subsequent runs.

```sh
lake build +ReasLib.Analysis.Matrix.OrderedSpectrum
lake build +ReasLib.CategoryTheory.Filtration.Strict
lake build +ReasLib.NumberTheory.LSeries.RiemannHypothesis
lake build +ReasLib.Geometry.DifferentialGeometry.Topology.ThreeManifold.Poincare
```

On a Slurm cluster with an AMD partition, the
[build script](scripts/build-amd.sh) submits both stages to compute nodes.
The full build starts only if the selected modules pass.
See [cluster builds](CONTRIBUTING.md#slurm-with-an-amd-partition) for logs
and instructions for a focused build alone.

```sh
scripts/build-amd.sh --then-full ReasLib.CategoryTheory.Filtration.Strict
```

Once ReasLib is a Lake dependency of your project, import an individual module
for the results you need.

```lean
import ReasLib.Optimization.Algorithms.GradientDescent.Descent
```

The library also provides the [top-level entry point](ReasLib.lean).
For the full library on Lean 4.35, use an ordinary import in a file without
a `module` header. The following checks locate the public statements.

```lean
import ReasLib

#check DifferentialGeometry.Topology.poincare_conjecture
#check DifferentialGeometry.Topology.smooth_poincare_conjecture
#check riemannHypothesis
#check riemannZeta_eq_zero_re
#check LFunction_ne_zero_of_half_lt_re
#check LFunction_eq_zero_re
#check LFunction_eq_zero_re_of_isPrimitive
```

## Contributing

We welcome reusable Lean definitions, lemmas, and theorems, as well as proof
fixes and documentation improvements. Changes to Lean source or build
configuration must pass a full `lake build` before merge. See the
[contribution guide](CONTRIBUTING.md) for branch selection, attribution, and
validation steps.

## Sources and license

ReasLib includes material from textbook and paper formalizations. ReasLib’s
own code is distributed under the Apache License 2.0. Third-party source
notices are preserved, including the [MIT license for Lean RL Theory](LICENSES/LeanRLTheory.LICENSE).
[Attribution](ATTRIBUTION.md) · [License](LICENSE)

## Acknowledgement

We thank the authors of the works formalized in ReasLib and the contributors
to the projects below.

[Book list](SOURCES.md#books) · [Paper list](SOURCES.md#papers-and-notes)

### Projects we build on

- Algebraic geometry from Johan de Jong and the contributors to [**The Stacks Project**](https://stacks.math.columbia.edu/)
- Lean formalizations of algebra and category theory from [**AxiomMath/Stacks**](https://github.com/AxiomMath/Stacks/tree/c496df0d9beea9deaeabcea8492605f9a0a2313b/StacksCore)
- Poincaré and Ricci flow from [**DifferentialGeometry**](https://github.com/qinz1yang/differential-geometry/tree/788efe97894474c032de6dfb1289d515f613d15a) · [Upstream notices](LICENSES/DifferentialGeometry/NOTICE)
- Mathematical optimization from [**Optlib**](https://github.com/optsuite/optlib)
- Matrix decomposition formalizations from [**MatDecompFormal**](https://github.com/wl-ma/MatDecompFormal)
- Statistical learning theory from [**lean-stat-learning-theory**](https://github.com/YuanheZ/lean-stat-learning-theory)
- Fixed-point iteration results from [**fixed-point-iterations-in-lean**](https://github.com/TTony2019/fixed-point-iterations-in-lean)
- Reinforcement learning theory from [**rl-theory-in-lean**](https://github.com/ShangtongZhang/rl-theory-in-lean)
- Riemann hypothesis and Dirichlet L-functions from [**GRH compact**](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact) · [Upstream notices](LICENSES/GRH/NOTICE)
- Navier–Stokes formalizations on `lean-4.35` adapted from [**OpenAI mathematical formalizations**](https://github.com/openai/math/tree/adc7f1241b42e322a6451854ab7e4b4c146bf78a)

## Main Contributors

- Chenyi Li, School of Mathematical Sciences, Peking University, CHINA (lichenyi@stu.pku.edu.cn)
- Zichen Wang, School of Mathematical Sciences, Peking University, CHINA (princhernwang@gmail.com)
- Zaiwen Wen, Beijing International Center for Mathematical Research, Peking University, CHINA (wenzw@pku.edu.cn)

## Contributors

- Wanli Ma, Ziyu Wang, Shu Miao, Min Cui


## Copyright

Copyright © 2026 Chenyi Li, Zichen Wang, Zaiwen Wen. All rights reserved.
