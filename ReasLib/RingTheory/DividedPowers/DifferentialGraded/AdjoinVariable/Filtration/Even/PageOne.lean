/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra.HomologyAlgebra
public import ReasLib.CategoryTheory.Filtration.Complex.MorphismShift
public import ReasLib.CategoryTheory.Filtration.HomologicalComplex.TwoStep
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import ReasLib.Algebra.Homology.Embedding.DownNat.Homology
public import ReasLib.RingTheory.DividedPowers.DifferentialGraded.AdjoinVariable.Filtration.Even

/-!
# The first page of the exponent filtration on an even cell

A monomial of exponent `i` has decreasing filtration degree `-i`.
A coefficient of chain degree `k` multiplied by `T^[i]` has cochain degree `-(k + i * d)`.
The two entries of the bidegree sum to this total degree.
-/

@[expose] public section

namespace DividedPowerChainAlgebra.Adjoin.Even.Extension.ExponentFiltration.PageOne

/-- The cochain total degree of a base degree-`k` coefficient multiplying `T^[i]`. -/
def totalDegree (d : ℕ+) (k i : ℕ) : ℤ := -((k + i * (d : ℕ) : ℕ) : ℤ)

/-- The first-page bidegree of a base degree-`k` coefficient multiplying `T^[i]`. -/
def bidegree (d : ℕ+) (k i : ℕ) : ℤ × ℤ :=
  let p := -(i : ℤ)
  (p, totalDegree d k i - p)

end DividedPowerChainAlgebra.Adjoin.Even.Extension.ExponentFiltration.PageOne
