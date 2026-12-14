# ReasLib

ReasLib brings together formal mathematics from independent Lean libraries,
textbook formalizations, and research projects. Built on mathlib, it organizes
reusable definitions and theorems into a single Lean 4 library that other
projects can import by subject.

## Lean versions

ReasLib is available for two Lean versions. Use the branch that matches your
project's Lean toolchain.

| Lean version | Branch |
| --- | --- |
| 4.32.0 | [`main`](https://github.com/optpku/ReasLib/tree/main) (default) |
| 4.35.0 | [`lean-4.35`](https://github.com/optpku/ReasLib/tree/lean-4.35) |

## Motivation

A useful result often lives inside a development organized around a particular
book or paper. Grouping related results by subject makes them easier to find
and reuse across projects. For example, a proof about gradient descent can
import the descent estimates it needs directly from the optimization modules.

## Library at a glance

The counts include the top-level entry point and the modules under `ReasLib/`.
Declaration counts use keywords in the source after removing comments.

| Lean source inventory | Count |
| --- | ---: |
| Modules | 51,877 |
| Lean source lines | 9,177,039 |
| Definitions, abbreviations, structures, classes, and inductive types | 87,009 |
| Theorems, lemmas, and instances | 257,251 |
| Total source declarations | 344,260 |

## Selected formalizations

**Riemann hypothesis and Dirichlet L-functions.** The formalization covers
the real parts of nontrivial zeros of the Riemann zeta function and
Dirichlet L-functions, including the case of primitive characters.
[Lean source](ReasLib/NumberTheory/LSeries/RiemannHypothesis.lean)

**Poincaré conjecture.** The library includes both the topological and smooth
versions in dimension three, with proofs drawing on Ricci flow and surgery.
[Lean source](ReasLib/Geometry/DifferentialGeometry/Topology/ThreeManifold/Poincare.lean)

**Sendov’s conjecture.** For a polynomial of degree at least two whose roots
all lie in the closed unit disk, each root lies within distance one of a
zero of the derivative. [Lean source](ReasLib/Analysis/Polynomial/Sendov.lean)

**Navier–Stokes equations (Lean 4.35).** The `lean-4.35` branch includes
formalizations of universal computation and velocity-field detection in
forced three-dimensional incompressible flows. [Lean source](https://github.com/optpku/ReasLib/tree/lean-4.35/ReasLib/Analysis/FluidMechanics/NavierStokes)

### Optimization and machine learning

- **Integer programming.** Finite convergence of the linear Lovász–Schrijver
  hierarchy to the 0–1 hull, and the existence of a cutting-stock optimum that
  meets demand exactly. [Lovász–Schrijver convergence](ReasLib/Optimization/IntegerProgramming/LovaszSchrijver/Convergence.lean) · [Cutting stock](ReasLib/Optimization/IntegerProgramming/CuttingStockOptimality.lean)
- **Statistical learning.** High-probability prediction error bounds for
  least-squares regression with Gaussian noise, in terms of the design matrix
  rank. [Lean source](ReasLib/StatisticalLearning/LeastSquares/LinearRegression/MinimaxRate.lean)
- **Reinforcement learning.** Almost-sure convergence of linear temporal-difference
  learning with independent or Markov samples. [Lean source](ReasLib/Probability/ReinforcementLearning/Algorithm/LinearTD.lean)

## Mathematical coverage

![Map of ReasLib by mathematical subject, with a closer look at probability and machine learning](assets/reaslib-library-map.png)

| Area | Representative topics |
| --- | --- |
| Algebraic geometry | Schemes, algebraic spaces, and algebraic stacks |
| Category theory | Sites, sheaves, localization, and categorical limits |
| Algebra | Modules, homological algebra, and derived categories |
| Ring theory | Localization of rings, graded algebras, and catenarity |
| Group theory | Free groups, Nielsen transformations, and Schreier's rank formula |
| Analysis | Real analysis, convexity, and differentiability |
| Functional analysis | Sequence spaces and duality |
| Optimization | Integer programming, gradient descent, proximal methods, and quasi-Newton methods |
| Machine learning | Least-squares regression, Q-learning, and temporal-difference learning |
| Topology | Compactness, compactification and the Poincaré conjecture |
| Differential geometry | Riemannian curvature, Ricci flow and surgery |
| Algebraic topology | Simplicial sets and homotopy |
| Linear algebra | Matrix rank and spectral estimates |
| Measure theory | Measurable functions and integration |
| Probability | Joint distributions, sampling, and probability bounds |
| Number theory | Heights, Hecke operators, the Riemann zeta function and Dirichlet L-functions |
| Field theory | Galois theory and integral closures |
| Representation theory | Group homology and cohomology, discrete series and Weil representations |
| Combinatorics | Quiver paths, clutters, and Steiner triple systems |
| Logic | Relations and function iteration |
| Computability | Register machines and primitive recursion |
| Information theory | Entropy and prefix codes |

The source tree follows these subject areas. [Browse the Lean modules](ReasLib/)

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

Each branch pins Lean and its dependencies in [lean-toolchain](lean-toolchain),
[lakefile.lean](lakefile.lean), and [lake-manifest.json](lake-manifest.json).
From the repository root on your chosen branch, run these commands.

```sh
lake exe cache get
lake build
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
