# ReasLib

ReasLib is a reusable Lean 4 mathematics library built on mathlib. It brings
definitions, lemmas, and theorems from formalized textbooks and research papers
into subject-based modules that other Lean projects can import.

## Lean versions

ReasLib is available for two Lean versions. Use the branch that matches your
project's Lean toolchain.

| Lean version | Branch |
| --- | --- |
| 4.32.0 | [`main`](https://github.com/optpku/ReasLib/tree/main) (default) |
| 4.35.0 | [`lean-4.35`](https://github.com/optpku/ReasLib/tree/lean-4.35) |

## Motivation

ReasBook organizes formalizations around the books and papers they follow, so
readers can see each statement and proof in its original mathematical context.
ReasLib takes selected material from those formalizations and organizes it by
mathematical subject. A proof about gradient descent, for example, can import
the relevant descent estimates from ReasLib without depending on a particular
chapter's development. This gives formalizations from different sources a
shared place for definitions and results that can be used across projects.
[Explore ReasBook](https://github.com/optpku/ReasBook)

## Library at a glance

| Lean source inventory | Count |
| --- | ---: |
| Modules | 31,863 |
| Lean source lines | 3,734,522 |
| Definitions and abbreviations | 50,421 |
| Theorems and lemmas | 109,278 |

Counts cover `ReasLib.lean` and `ReasLib/`, including private declarations.
Source lines include blank lines and comments.

## Mathematical coverage

| Area | Representative topics |
| --- | --- |
| Algebraic geometry | Schemes, algebraic spaces, and algebraic stacks |
| Category theory | Sites, sheaves, localization, and categorical limits |
| Algebra | Modules, homological algebra, and derived categories |
| Ring theory | Localization of rings, graded algebras, and catenarity |
| Group theory | Free groups, Nielsen transformations, and Schreier's rank formula |
| Analysis | Real analysis, convexity, and differentiability |
| Functional analysis | Sequence spaces and duality |
| Optimization | Gradient descent, proximal methods, and quasi-Newton methods |
| Topology | Compactness and compactification |
| Algebraic topology | Simplicial sets and homotopy |
| Linear algebra | Matrix rank and spectral estimates |
| Measure theory | Measurable functions and integration |
| Probability | Joint distributions, sampling, and probability bounds |
| Number theory | Heights and Hecke operators |
| Field theory | Galois theory and integral closures |
| Representation theory | Group homology and cohomology |
| Combinatorics | Quiver paths, clutters, and Steiner triple systems |
| Logic | Relations and function iteration |
| Computability | Register machines and primitive recursion |
| Information theory | Entropy and prefix codes |

The source tree follows these subject areas. [Browse the Lean modules](ReasLib/)

## Search ReasLib

ReasLib Search is a ReasAtlas service that pairs English descriptions of
ReasLib results with their Lean declarations. Semantic search lets you start
from a proof goal or a mathematical question before you know a declaration's
name. Each hit includes the Lean type, import module, English statement, and
a link to the Lean source.

Include the mathematical setting and the step you need. For example, specify
that the objective has two blocks and ask how the second proximal gradient
update uses the first block.

```sh
curl --fail-with-body --silent --show-error --max-time 30 \
  https://atlas.reaslab.io/api/v1/search/reaslib/search \
  -H 'Content-Type: application/json' \
  --data '{
    "query": ["For a composite objective in two blocks, how does the second proximal gradient update use the updated first block?"],
    "num_results": 10,
    "mode": "semantic"
  }'
```

Semantic search is the default. The examples request up to 10 hits per query.
The HTTP API uses 6 when `num_results` is omitted. The response has one array
of ranked hits per query, in input order. The first hit's declaration is
in `[0][0].result`. Join `module_name` and `name` separately with dots to obtain
the import path and declaration name. Open `doc_url` to retrieve the Lean
source.

If you already know the Lean identifier or need to match an exact phrase,
repeat the HTTP request with `"mode": "keyword"`.

### From Lean

In a project with LeanSearchClient, set the endpoint in the environment that
launches Lean or the editor.

```sh
export LEANSEARCHCLIENT_LEANSEARCH_API_URL=https://atlas.reaslab.io/api/v1/search/reaslib/search
```

```lean
import LeanSearchClient

set_option leansearch.queries 10

#leansearch "For a composite objective in two blocks, how does the second proximal gradient update use the updated first block?"
```

Agents can use the [ReasLib Search skill](.agents/skills/reaslib-search/SKILL.md)
to search and verify declarations against a local checkout.

## Build and import

Each branch pins Lean and its dependencies in [lean-toolchain](lean-toolchain),
[lakefile.lean](lakefile.lean), and [lake-manifest.json](lake-manifest.json).
From the repository root on your chosen branch, run:

```sh
lake exe cache get
lake build
```

Once ReasLib is a Lake dependency of your project, import an individual module
for the results you need:

```lean
import ReasLib.Optimization.Algorithms.GradientDescent.Descent
```

The library also provides the [top-level entry point](ReasLib.lean).

## Sources and license

ReasLib includes material from textbook and paper formalizations and from the
Stacks Project. The Lean code is distributed under Apache License 2.0.
Attribution and source-specific license terms are documented separately.
[Attribution](ATTRIBUTION.md) · [License](LICENSE)

## Contributors

### Main Contributors

- Chenyi Li, School of Mathematical Sciences, Peking University, CHINA (lichenyi@stu.pku.edu.cn)
- Zichen Wang, School of Mathematical Sciences, Peking University, CHINA (princhernwang@gmail.com)
- Zaiwen Wen, Beijing International Center for Mathematical Research, Peking University, CHINA (wenzw@pku.edu.cn)

### Formalization

- Wanli Ma, Ziyu Wang, Shu Miao, Min Cui


## Copyright

Copyright © 2026 Chenyi Li, Zichen Wang, Zaiwen Wen. All rights reserved.
