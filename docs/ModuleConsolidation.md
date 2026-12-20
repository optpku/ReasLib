# Import path migration for Lean 4.35

Code using `import ReasLib` or one of its 31 subject and support entries
needs no import changes. For a direct import, find its full name in the
[import ledger](ImportMoves.tsv). The 16,891 retired files included 11,569
with imports and comments alone, 3,518 with empty namespace blocks and
1,804 with local setup. The `source_repositories` column preserves the
repositories credited by each file.

Among the files with local setup, 101 declared notation for use within
the file. Lean generated 521 private definitions for this notation.
These parser definitions disappeared with their files. The other 16,790
retired files contributed no compiled constants. No mathematical declaration
was removed. A client that inspected parser metadata or opened an empty
namespace may need to drop the old reference.

In a Lean module, replace a public import with `public import` for every
name in `replacements`. Use ordinary `import` for `private_imports`.
For a private import use ordinary imports throughout. In a file without
a `module` header use ordinary imports. Each cell lists space-separated
module names. A path can expand to several modules, including dependencies
outside ReasLib. The replacement list describes imports, while a declaration
still belongs to the module that defines it.

For example, the old `ReasLib.Algebra.Amitsur.Acyclic` route expands to

```lean
import ReasLib.Algebra.Amitsur.Complex
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
```

## Find the source

From the repository root, use [the lookup script](../scripts/resolve_import.py)
with a dotted module name or a Lean source path. It reads the local tables
and needs Python 3.9 or newer. The default output can be pasted into a
Lean file. Use `--public` when replacing a public import.

```sh
python3 scripts/resolve_import.py ReasLib.Algebra.Algebra.Pi
python3 scripts/resolve_import.py --paths ReasLib/Algebra/Algebra/Pi.lean
python3 scripts/resolve_import.py --origins ReasLib.Probability.Martingale.ContinuousOptionalStopping
```

The first command gives `import Mathlib.Algebra.Algebra.Pi`. The second
prints the corresponding file in the pinned mathlib checkout. It defines
[`Pi.algebraMap_def` and `Pi.algebraMap_apply`](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/Algebra/Pi.lean#L43-L48).

Here the base ring is fixed. The related
[product-ring identity in StacksFrontier](https://github.com/AxiomMath/Stacks/blob/c496df0d9beea9deaeabcea8492605f9a0a2313b/StacksFrontier/RingTheory/IntegralClosure/Pi.lean#L53-L57)
allows a different base ring in each coordinate.

Some old module comments described a mathematical goal. For instance,
`ReasLib.AlgebraicGeometry.Scheme.Blowup.CommonRefinement` had no
declaration. The finite-family result for admissible blowups is
[`Stacks.Blowup.exists_admissibleBlowup_dominating`](https://github.com/AxiomMath/Stacks/blob/c496df0d9beea9deaeabcea8492605f9a0a2313b/StacksFrontier/AlgebraicGeometry/Blowup/AdmissibleDominating.lean#L437).
It belongs to StacksFrontier, outside the
[StacksCore integration](../ATTRIBUTION.md#stacks-project-and-stackscore).
The dependencies listed for the old file do not supply that result.

The `comment_tags` column records explicit `@stack` references from
1,349 retired files. It lists 1,201 distinct tags. A dash means that
the file had no such reference. For example, the former determinant
perturbation file cited [Tag 0FJK](https://stacks.math.columbia.edu/tag/0FJK)
and declared a local notation. The related
[`determinantEquiv_eq_of_homotopic_surjections`](https://github.com/AxiomMath/Stacks/blob/c496df0d9beea9deaeabcea8492605f9a0a2313b/StacksFrontier/Homology/TwoTermComplex/DeterminantLine/Homotopy.lean#L648-L652)
is in StacksFrontier. Use the first command below to read the citations
and the second to find declarations registered by the StacksCore integration.

```sh
python3 scripts/resolve_import.py --references ReasLib.Algebra.Homology.CochainComplex.Determinant.Perturbation
python3 scripts/resolve_import.py --tag 000C
```

The former `ReasLib.Geometry.DifferentialGeometry.External.DeGiorgi.BallExtension`
file also declared a local notation. The proof of
[`DeGiorgi.exists_unitBall_W1p_extension`](../ReasLib/Geometry/DifferentialGeometry/External/DeGiorgi/BallExtensionEstimates.lean#L165)
is in `BallExtensionEstimates`. Import that module to use the theorem.

The former `ReasLib.Algebra.Homology.SpectralSequence.Grothendieck`
entry grouped related modules, including the
[spectral sequence definitions](../ReasLib/Algebra/Homology/SpectralSequence/Grothendieck/Basic.lean).
The upstream
[existence theorem for a composite of right derived functors](https://github.com/AxiomMath/Stacks/blob/c496df0d9beea9deaeabcea8492605f9a0a2313b/StacksFrontier/Algebra/Homology/SpectralSequence/Grothendieck.lean#L72-L153)
also belongs to StacksFrontier. The local entry contained no proof of it.

For the 16,891 paths reviewed in the import ledger, the
[declaration history](DeclarationOrigins.tsv) tracks 157 named declarations,
including 121 theorems and lemmas, found in earlier snapshots of seven
paths. Use `--origins` to see the current file and line,
old and current names, and the kind of change. Each historical row identifies
its source revision. Some helpers were generalized, renamed or replaced by
a local instance. Private names and old signatures may be unavailable to
clients. The remaining paths had no recorded declaration in the checked
history, which begins at `541b52ac5` for the oldest files.

After changing imports, check any `open` or `open scoped` commands.
A former module could register an otherwise empty namespace. Remove only
arguments that no longer resolve and build the affected file.

## Sources reorganized by subject

The [RH import table](RiemannHypothesis/Imports.tsv) maps 214 former paths
to 213 current modules. The former `Main` and `Nonvanishing` modules share
[one L-series file](../ReasLib/NumberTheory/LSeries/RiemannHypothesis.lean).

The [StacksCore table](StacksCore.tsv) lists the destinations of all 445
source files at the [pinned revision](../ATTRIBUTION.md#stacks-project-and-stackscore).
Use `--paths` with the original StacksCore path. It prints one file per
line, including mathlib files where appropriate. For four sources, some
tags are registered in additional modules. The tool prints those locations
separately on standard error. Adapted results may have new names or types.

```sh
python3 scripts/resolve_import.py --paths ReasLib.NumberTheory.RiemannHypothesis.Main
python3 scripts/resolve_import.py --paths StacksCore/CategoryTheory/Filtration/Strict.lean
```

### Find a declaration by Stacks tag

The [tag index](StacksTags.tsv) covers 1,157 mappings for 508 distinct tags
in the pinned StacksCore sources. A tag can refer to several declarations.
Use the following command to print one line for each distinct declaration
and registration file. The columns give the source path with a one-based
line number, the current Lean name and the file that registers the tag.

```sh
python3 scripts/resolve_import.py --tag 000C
```

For tag `000C`, the proof of `ZFSet.exists_mem_vonNeumann` is in
[mathlib](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/SetTheory/ZFC/VonNeumann.lean#L84-L85).
[SetTheory/References.lean](../ReasLib/SetTheory/References.lean#L19)
registers this result with `add_to_stacks`. Removing that command would lose
the reference. The registration and declaration files differ in 700 mappings.

The table retains each source name and module even when several rows
identify the same current declaration. It covers the StacksCore integration.
Other Stacks tags may be available in mathlib. For references to Lean itself,
the script looks for the source under `LEAN_SYSROOT` or the pinned Elan
toolchain. If unavailable, the printed path starts with `$(lean --print-prefix)`.

## Earlier migrations

The [original consolidation table](ModuleConsolidation.tsv) records 508 older
paths, each with one direct consumer at that stage. First look up the second
column. If that destination is also retired, follow it through the import
ledger. The [two-step routes](ConsolidationRoutes.tsv) cover all 487 such
rows, which are shells or indexes. The remaining 21 destinations in the
table's rows are still directly importable.

For example, replace `import ReasLib.Analysis.Polynomial.RootRotation` with
`import ReasLib.Analysis.Polynomial.Sendov`. The lemma
`Polynomial.roots_scaleVariable_norm_le` keeps its name.

The 228 destinations absorb 243 index modules, 251 shells with no declarations,
and 14 source files containing 22 named declarations. The last column records
the space-separated names moved from each source file. A dash indicates an
index or shell. Compiler-generated internal names are excluded.
For all 22 moved declarations, `--origins` prints the new file and line.
For example, the lemma above moved from line 26 of `RootRotation.lean`
to [line 43 of Sendov.lean](../ReasLib/Analysis/Polynomial/Sendov.lean#L43).

```sh
python3 scripts/resolve_import.py --origins ReasLib.Analysis.Polynomial.RootRotation
```

The [additional retirement list](Retired435.txt) records 586 more module
paths. All are present in revision `497cc8961`. The check requires them to
be unique and absent from the root import graph and the other two lists.
The three former
compatibility imports under `NumberTheory.PrimeNumberTheoremAnd.Unused`
are covered by the import ledger and the [analysis module list](../ATTRIBUTION.md#primenumbertheoremand).

### Finding an earlier geometry result

For 64 of those earlier paths, the [declaration history](DeclarationOrigins.tsv)
also lists 187 public results. This is a partial index. Each `same-type` row
matches a compiled DifferentialGeometry theorem to a current theorem after
aligning universe parameters and ignoring binder names. The proofs may differ.
The `corollary` row points to the result used in the
[checked derivation](../scripts/CheckModuleConsolidation.lean).

For example, the four public results formerly in `SymmetricCutoff` now use
[`Real.smoothTransition.one_sub` and `strictMonoOn`](../ReasLib/Analysis/SpecialFunctions/SmoothTransitionBounds.lean)
and [`Real.smoothTransition.integral_zero_one`](../ReasLib/Analysis/SpecialFunctions/SmoothTransition/Interval.lean).
The [standard cap profile](../ReasLib/Geometry/DifferentialGeometry/Geometry/Metric/StandardCap/Profile.lean)
uses the last result directly. Use the following commands to compare current
locations with the full historical source in a clone containing the revision.

```sh
python3 scripts/resolve_import.py --origins ReasLib.Geometry.DifferentialGeometry.Analysis.Calculus.Cutoff.SymmetricCutoff
git show 497cc8961:ReasLib/Geometry/DifferentialGeometry/Analysis/Calculus/Cutoff/SymmetricCutoff.lean
```

For any of the 586 paths, the lookup script prints a `git show` command when
no direct import replacement is known. A result may have a different name or
follow from a more general statement in another subject.

After building the library, run
`lake env lean --tstack=400000 scripts/CheckModuleConsolidation.lean`.
It checks that retired paths are absent, all replacement modules are loaded,
the two-step routes agree with the ledger, and each moved declaration still
belongs to its recorded destination.
