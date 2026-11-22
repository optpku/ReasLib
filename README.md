# ReasLib

ReasLib is a reusable Lean 4 mathematics library built on mathlib. It brings
definitions, lemmas, and theorems from formalized textbooks and research papers
into subject-based modules that other Lean projects can import.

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
| Modules | 27,714 |
| Definitions and abbreviations | 26,560 |
| Theorems and lemmas | 28,242 |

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

## Build and import

The repository pins Lean and its dependencies in [lean-toolchain](lean-toolchain),
[lakefile.lean](lakefile.lean), and [lake-manifest.json](lake-manifest.json).
From the repository root, run:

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
