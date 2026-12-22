# ReasLib source inventory

Measured on 2026-12-22 with Lean 4.35.0. The [root module](../ReasLib.lean)
imports 31 subject and support entries. Together they reach all
34,911 source files. A direct import such as
`ReasLib.Analysis.Fourier.Fejer` loads only that module and its dependencies.

## Theorems and proofs

The library contains 6,846,977 lines of Lean code after excluding blank
lines and lines containing only comments. This includes imports, definitions,
instances, theorem statements and proofs. External dependencies are excluded.

The source tree contains **182,737 theorems and 49,725 lemmas**.
Their statements and proofs occupy **5,524,406 lines** of the
8,239,503 physical source lines (67.05%).
Excluding blank lines and lines containing only comments gives
5,460,938 lines of statements and proofs.

These counts include explicit private declarations. Each result is counted
where its `theorem` or `lemma` is written. An `alias` adds no entry.
For example, the [three ADMM certificate tables](ModuleConsolidation.md#admm-simplification-rules)
use one set of 81 rules. Definitions include abbreviations, opaque declarations,
structures, classes and inductive types. The 34 anonymous examples
are separate from the declaration totals. The compiled ReasLib modules
contribute 651,030 declaration records, including generated helpers.

34,784 files contain at least one counted declaration. Of these,
28,985 contain a theorem or lemma. The remaining 127 files
include 32 entry points and 95 modules with commands such as notation
declarations, reference tags, exports and checks.

## Import paths

The root and its 31 immediate entries provide indexes by subject.
The five files that exceeded 10,000 lines now each prove a final result and
import smaller modules for intermediate results. The longest file in the
library has 8,626 lines. See the [new import paths and declaration
changes](ModuleConsolidation.md#changes-since-1b3ad10).

The [earlier import cleanup](ModuleConsolidation.md) reduced 51,783 files
to 34,892 at revision [`1b3ad10`](https://github.com/optpku/ReasLib/commit/1b3ad10dce05409c1a0bf317353577fbd96f5f3d).
Later changes split large files, introduced shared modules, removed two
copies of a private helper and retired 85 modules after consolidating
their results. The [import ledger](ImportMoves.tsv) covers 16,978 paths.
Use the [public declaration table](CanonicalDeclarations.tsv) to find
the current names and arguments, and the
[declaration history](DeclarationOrigins.tsv) for earlier migrations.

## Overlap between results

We compared the compiled types and proof terms of all 232,462 explicit
theorems and lemmas. The comparison uses Lean's `Expr.eqv` after renaming
universe parameters by position. It ignores binder names and annotations.
Different statements can still describe the same mathematics.

| Comparison | Groups | Declarations in those groups | Groups with only public names |
| --- | ---: | ---: | ---: |
| Same type | 0 | 0 | 0 |
| Same type and proof term | 0 | 0 | 0 |

The two counts overlap. The comparison excludes definitions, instances,
aliases and automatically generated declarations. Before this consolidation,
808 groups shared a type and proof term, including 42 groups with only
public names.

## Measuring statement and proof lines

For each theorem or lemma the span starts on the keyword line and ends on
the last line of the declaration. Overlapping spans in a file count once.
Lean's source indexes supplied 232,445 spans after checking
source and index hashes. The remaining 17 spans were
checked against the source. File totals include the root and subject entries.

## By subject

A file belongs to its top-level subject. The table counts a result once,
even if many other subjects import it.

| Subject | Files | Theorems and lemmas | Statement and proof lines | Definitions | Instances |
| --- | ---: | ---: | ---: | ---: | ---: |
| [Algebra](../ReasLib/Algebra.lean) | 1,513 | 3,213 | 26,102 | 5,338 | 560 |
| [AlgebraicGeometry](../ReasLib/AlgebraicGeometry.lean) | 3,072 | 4,410 | 36,327 | 9,509 | 857 |
| [AlgebraicTopology](../ReasLib/AlgebraicTopology.lean) | 211 | 854 | 23,110 | 774 | 67 |
| [Analysis](../ReasLib/Analysis.lean) | 3,553 | 32,483 | 648,643 | 6,957 | 225 |
| [CategoryTheory](../ReasLib/CategoryTheory.lean) | 1,825 | 4,417 | 31,074 | 5,602 | 699 |
| [Combinatorics](../ReasLib/Combinatorics.lean) | 72 | 689 | 15,526 | 245 | 11 |
| [Complexity](../ReasLib/Complexity.lean) | 13 | 74 | 855 | 48 | 0 |
| [Computability](../ReasLib/Computability.lean) | 27 | 508 | 5,387 | 156 | 2 |
| [Data](../ReasLib/Data.lean) | 99 | 411 | 5,975 | 127 | 13 |
| [Dynamics](../ReasLib/Dynamics.lean) | 23 | 114 | 3,520 | 12 | 0 |
| [FieldTheory](../ReasLib/FieldTheory.lean) | 100 | 339 | 3,879 | 161 | 33 |
| [FunctionalAnalysis](../ReasLib/FunctionalAnalysis.lean) | 33 | 225 | 2,615 | 61 | 0 |
| [Geometry](../ReasLib/Geometry.lean) | 17,800 | 118,750 | 3,516,547 | 24,462 | 10,378 |
| [GroupTheory](../ReasLib/GroupTheory.lean) | 87 | 537 | 8,004 | 347 | 43 |
| [InformationTheory](../ReasLib/InformationTheory.lean) | 10 | 92 | 2,086 | 26 | 1 |
| [Lean](../ReasLib/Lean.lean) | 2 | 0 | 0 | 0 | 0 |
| [LinearAlgebra](../ReasLib/LinearAlgebra.lean) | 439 | 2,996 | 47,844 | 1,662 | 45 |
| [Logic](../ReasLib/Logic.lean) | 7 | 17 | 129 | 8 | 0 |
| [MeasureTheory](../ReasLib/MeasureTheory.lean) | 330 | 3,324 | 74,116 | 486 | 70 |
| [ModelTheory](../ReasLib/ModelTheory.lean) | 7 | 46 | 654 | 14 | 5 |
| [NumberTheory](../ReasLib/NumberTheory.lean) | 680 | 6,074 | 68,304 | 2,199 | 494 |
| [Optimization](../ReasLib/Optimization.lean) | 2,304 | 36,614 | 652,585 | 20,484 | 86 |
| [Order](../ReasLib/Order.lean) | 40 | 149 | 1,801 | 55 | 3 |
| [Probability](../ReasLib/Probability.lean) | 702 | 8,848 | 255,634 | 1,890 | 151 |
| [RepresentationTheory](../ReasLib/RepresentationTheory.lean) | 239 | 2,181 | 15,396 | 919 | 121 |
| [RingTheory](../ReasLib/RingTheory.lean) | 1,197 | 2,544 | 26,675 | 3,308 | 337 |
| [Set](../ReasLib/Set.lean) | 13 | 54 | 456 | 24 | 0 |
| [SetTheory](../ReasLib/SetTheory.lean) | 6 | 14 | 151 | 17 | 1 |
| [StatisticalLearning](../ReasLib/StatisticalLearning.lean) | 61 | 1,083 | 30,285 | 251 | 19 |
| [Tactic](../ReasLib/Tactic.lean) | 3 | 0 | 0 | 15 | 0 |
| [Topology](../ReasLib/Topology.lean) | 442 | 1,402 | 20,726 | 836 | 133 |
| [Root](../ReasLib.lean) | 1 | 0 | 0 | 0 | 0 |
| **Total** | 34,911 | 232,462 | 5,524,406 | 85,993 | 14,354 |

## Integration coverage

The [Poincaré entry](../ReasLib/Geometry/DifferentialGeometry/Topology/ThreeManifold/Poincare.lean)
reaches 14,307 ReasLib modules. The
[Riemann hypothesis entry](../ReasLib/NumberTheory/LSeries/RiemannHypothesis.lean)
reaches 889. These counts include each entry itself.
Their import graphs share 52 modules.

The [shared dependency check](../scripts/CheckPoincareRHShared.lean) follows
constants in the types and proofs of
`DifferentialGeometry.Topology.poincare_conjecture` and
`riemannHypothesis`. It finds 141 shared declarations across
37 ReasLib modules. Of the shared declarations, 99 have non-internal names.
This check counts only declarations with an unambiguous defining module
in both dependency graphs.

The [StacksCore integration](../ATTRIBUTION.md#stacks-project-and-stackscore)
covers 445 upstream modules. Results from 439 map to ReasLib, five map to
Mathlib, and one uses both. The audit checked 3,073 signatures and all
1,157 [mappings for 508 distinct tags](StacksTags.tsv). In 700 mappings,
the file that registers the tag differs from the file that defines the result.
These counts concern the StacksCore subtree at the
revision in the attribution record.

Two examples show how shared constructions enter the library.

- [Matrix equivalence](../ReasLib/Algebra/CentralSimple/BrauerGroup/Group.lean#L47)
  is defined for semiring algebras over a commutative semiring. Compatibility
  with tensor products then makes multiplication on the Brauer group
  independent of the representatives.
- [Decreasing filtrations](../ReasLib/CategoryTheory/Filtration/Basic.lean)
  use Mathlib's `FilteredObject` indexed by the opposite order on integers.
  The [comparison of strictness conditions](../ReasLib/CategoryTheory/Filtration/Strict.lean#L571)
  identifies the extra kernel condition needed for the pullback criterion.
  [Filtered complexes](../ReasLib/CategoryTheory/Filtration/HomologicalComplex/Functors.lean)
  reuse the maps and composition laws at each step.

## Source credits

Every Lean file in the library links to a repository before its first import.
23,591 headers include at least one external repository, and
11,320 link only to ReasLib. A header may credit several
projects. See [attribution and licenses](../ATTRIBUTION.md) for the detailed
credits and [books and papers](../SOURCES.md) for mathematical references.

## Checking a checkout

On a fresh checkout, run the build from the repository root. With an
up-to-date build, the last three commands can run independently. They run the
[import and axiom check](../scripts/CheckReasLib.lean), the
[shared dependency check](../scripts/CheckPoincareRHShared.lean) and the
[import migration check](../scripts/CheckModuleConsolidation.lean).

```sh
lake build
lake env lean --tstack=400000 scripts/CheckReasLib.lean
lake env lean --tstack=400000 scripts/CheckPoincareRHShared.lean
lake env lean --tstack=400000 scripts/CheckModuleConsolidation.lean
```

The first check compares the loaded modules with the source tree and checks
dependencies on axioms for each declaration record. The permitted axioms
are `propext`, `Classical.choice` and `Quot.sound`. The second check verifies
30 named results used by both the Poincaré and RH proofs. The final
check verifies retired paths, replacement imports and defining modules
for all 353 public entries in the [declaration history](DeclarationOrigins.tsv).
Its other 13 entries document private declarations and local instances.
The same check verifies the current destinations and type fingerprints of
all 5,415 entries in the [public declaration table](CanonicalDeclarations.tsv).
