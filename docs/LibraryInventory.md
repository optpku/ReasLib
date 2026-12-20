# ReasLib source inventory

Measured on 2026-12-20 with Lean 4.35.0. The [root module](../ReasLib.lean)
imports 31 subject and support entries. Together they reach all
34,892 source files. A direct import such as
`ReasLib.Analysis.Fourier.Fejer` loads only that module and its dependencies.

## Theorems and proofs

The library contains 6,906,548 lines of Lean code after excluding blank
lines and lines containing only comments. This includes imports, definitions,
instances, theorem statements and proofs. External dependencies are excluded.

The source tree contains **185,370 theorems and 51,019 lemmas**.
Their statements and proofs occupy **5,578,351 lines** of the
8,309,888 physical source lines (67.13%).
Excluding blank lines and lines containing only comments gives
5,514,384 lines of statements and proofs.

Counts include explicitly private declarations. Definitions include
abbreviations, opaque declarations, structures, classes and inductive types.
The 34 anonymous examples are separate from the declaration totals.
The compiled ReasLib modules contribute 659,291 declaration records,
including generated helpers. These helpers are excluded from the source totals.

34,765 files contain at least one of the counted declarations.
Of these, 28,966 contain a theorem or lemma. The other
127 files include 32 entry points and 95 files with
commands such as notation declarations, reference tags, exports and checks.

## Import paths

Only the root and its 31 immediate entries serve as import-only indexes.
No other file consists solely of imports, comments or empty namespace blocks.
For the 16,891 retired paths, the [migration guide](ModuleConsolidation.md)
explains how to [look up replacement imports](ImportMoves.tsv) and
[locate declarations from earlier revisions](DeclarationOrigins.tsv).

The original build had 51,783 modules. The cleanup removed 521 private
definitions generated for unused local notation. All 659,288 other
compiled records keep their owners, types and proof or definition terms.
Three additional theorems in
[logarithmic series and integrals](../ReasLib/Analysis/PSeries/Log.lean)
give integrability, an exact tail integral and a vector-valued little-o estimate.
The comparison covers this import cleanup. Earlier changes to upstream
libraries have separate [migration records](ModuleConsolidation.md#earlier-migrations).

## Overlap between results

We compared the types and proof terms of all 236,389 source theorems
and lemmas in the compiled environment. The comparison uses Lean's
`Expr.eqv` after renaming universe parameters by position. It ignores
binder names and annotations. It does not attempt to prove mathematical
equivalence between different statements.

5,423 declarations form 2,392 groups
with a shared type. Among these, 2,466 declarations
form 1,050 groups that also share a proof term.
925 of the latter groups include a private
declaration. The remaining 125 groups contain
332 public declarations.

In 113 of the public groups, no defining module imports
another member’s module, even indirectly. In 12 groups
at least one module already imports another member’s module. Sharing a
proof can require a new dependency. Removing a theorem name can also break
clients that rely on a particular namespace or simplification rule.

## Measuring statement and proof lines

For each theorem or lemma the span starts on the keyword line and ends on
the last line of the declaration. Overlapping spans in a file count once.
Lean's source indexes supplied 236,371 spans after checking
source and index hashes. The remaining 18 spans were
checked against the source. File totals include the root and the subject entry points.

## By subject

A file belongs to its top-level subject. The table counts a result once,
even if many other subjects import it.

| Subject | Files | Theorems and lemmas | Statement and proof lines | Definitions | Instances |
| --- | ---: | ---: | ---: | ---: | ---: |
| [Algebra](../ReasLib/Algebra.lean) | 1,521 | 3,241 | 26,264 | 5,396 | 575 |
| [AlgebraicGeometry](../ReasLib/AlgebraicGeometry.lean) | 3,094 | 4,480 | 36,644 | 9,718 | 944 |
| [AlgebraicTopology](../ReasLib/AlgebraicTopology.lean) | 206 | 861 | 23,287 | 774 | 67 |
| [Analysis](../ReasLib/Analysis.lean) | 3,552 | 32,775 | 652,023 | 7,002 | 310 |
| [CategoryTheory](../ReasLib/CategoryTheory.lean) | 1,829 | 4,442 | 31,257 | 5,606 | 726 |
| [Combinatorics](../ReasLib/Combinatorics.lean) | 72 | 694 | 15,588 | 245 | 11 |
| [Complexity](../ReasLib/Complexity.lean) | 13 | 84 | 914 | 48 | 0 |
| [Computability](../ReasLib/Computability.lean) | 27 | 507 | 5,376 | 156 | 2 |
| [Data](../ReasLib/Data.lean) | 90 | 383 | 5,834 | 108 | 13 |
| [Dynamics](../ReasLib/Dynamics.lean) | 23 | 120 | 3,632 | 12 | 0 |
| [FieldTheory](../ReasLib/FieldTheory.lean) | 100 | 344 | 3,903 | 161 | 34 |
| [FunctionalAnalysis](../ReasLib/FunctionalAnalysis.lean) | 33 | 225 | 2,615 | 61 | 0 |
| [Geometry](../ReasLib/Geometry.lean) | 17,776 | 121,233 | 3,556,519 | 24,596 | 12,382 |
| [GroupTheory](../ReasLib/GroupTheory.lean) | 87 | 539 | 8,015 | 347 | 43 |
| [InformationTheory](../ReasLib/InformationTheory.lean) | 10 | 93 | 2,081 | 26 | 1 |
| [Lean](../ReasLib/Lean.lean) | 2 | 0 | 0 | 0 | 0 |
| [LinearAlgebra](../ReasLib/LinearAlgebra.lean) | 435 | 3,007 | 47,995 | 1,706 | 45 |
| [Logic](../ReasLib/Logic.lean) | 7 | 17 | 129 | 8 | 0 |
| [MeasureTheory](../ReasLib/MeasureTheory.lean) | 325 | 3,320 | 74,187 | 486 | 72 |
| [ModelTheory](../ReasLib/ModelTheory.lean) | 7 | 46 | 654 | 14 | 5 |
| [NumberTheory](../ReasLib/NumberTheory.lean) | 679 | 6,111 | 68,457 | 2,201 | 495 |
| [Optimization](../ReasLib/Optimization.lean) | 2,297 | 37,454 | 659,853 | 20,558 | 98 |
| [Order](../ReasLib/Order.lean) | 40 | 149 | 1,801 | 55 | 4 |
| [Probability](../ReasLib/Probability.lean) | 700 | 8,943 | 257,258 | 1,902 | 158 |
| [RepresentationTheory](../ReasLib/RepresentationTheory.lean) | 239 | 2,182 | 15,382 | 919 | 122 |
| [RingTheory](../ReasLib/RingTheory.lean) | 1,202 | 2,576 | 26,941 | 3,335 | 348 |
| [Set](../ReasLib/Set.lean) | 13 | 54 | 456 | 24 | 0 |
| [SetTheory](../ReasLib/SetTheory.lean) | 6 | 14 | 151 | 17 | 1 |
| [StatisticalLearning](../ReasLib/StatisticalLearning.lean) | 61 | 1,092 | 30,324 | 253 | 19 |
| [Tactic](../ReasLib/Tactic.lean) | 3 | 0 | 0 | 15 | 0 |
| [Topology](../ReasLib/Topology.lean) | 442 | 1,403 | 20,811 | 841 | 139 |
| [Root](../ReasLib.lean) | 1 | 0 | 0 | 0 | 0 |
| **Total** | 34,892 | 236,389 | 5,578,351 | 86,590 | 16,614 |

## Integration coverage

The [Poincaré entry](../ReasLib/Geometry/DifferentialGeometry/Topology/ThreeManifold/Poincare.lean)
reaches 14,233 ReasLib modules. The
[Riemann hypothesis entry](../ReasLib/NumberTheory/LSeries/RiemannHypothesis.lean)
reaches 888. These counts include each entry itself.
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

## Source credits

Every Lean file in the library links to a repository before its first import.
23,522 headers include at least one external repository, and
11,370 link only to ReasLib. A header may credit several
projects. See [attribution and licenses](../ATTRIBUTION.md) for the detailed
credits and [books and papers](../SOURCES.md) for mathematical references.

## Checking a checkout

From the repository root, run the full build, the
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
