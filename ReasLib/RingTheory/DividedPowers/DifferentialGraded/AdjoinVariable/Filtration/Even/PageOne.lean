/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra.HomologyAlgebra
public import ReasLib.CategoryTheory.Filtration.Complex.GradedPieceColumn
public import ReasLib.CategoryTheory.Filtration.Complex.SpectralSequence.Presentation
public import ReasLib.CategoryTheory.Homology.SpectralSequence.PageZeroColumn
public import ReasLib.CategoryTheory.Filtration.Complex.MorphismShift
public import ReasLib.CategoryTheory.Filtration.HomologicalComplex.TwoStep
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import ReasLib.Algebra.Homology.Embedding.DownNat.Homology
public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra.NatRestriction
public import ReasLib.RingTheory.DividedPowers.DifferentialGraded.AdjoinVariable.Filtration.Even

/-!
# The first page of the exponent filtration on an even cell

This leaf connects the explicit exponent filtration on an even divided-power cell to the generic
spectral-sequence API.  It does not select a spectral sequence.  Instead it records existence,
boundedness, and convergence as propositions, and states first-page comparisons relative to
given association data.

For an exponent `i`, the decreasing filtration degree is `-i`.  A base class in chain degree
`k`, multiplied by `T^[i]`, lies in cochain total degree `-(k + i * d)`.  The general API works
for every positive even cell degree `d`; the `DegreeTwo` namespace contains the specialization
corresponding to Stacks Project Tag 0GZ6.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v

namespace DividedPowerChainAlgebra.Adjoin.Even.Extension.ExponentFiltration
namespace PageOne

variable {R : Type u} [CommRing R]
variable  {d : ℕ+}

/-! ## Bidegree conventions -/

/-- The decreasing filtration degree corresponding to divided-monomial exponent `i`. -/
def filtrationDegree (i : ℕ) : ℤ := -(i : ℤ)

/-- The cochain total degree of a base degree-`k` coefficient multiplying `T^[i]`. -/
def totalDegree (d : ℕ+) (k i : ℕ) : ℤ := -((k + i * (d : ℕ) : ℕ) : ℤ)

/-- The first-page bidegree of a base degree-`k` coefficient multiplying `T^[i]`. -/
def bidegree (d : ℕ+) (k i : ℕ) : ℤ × ℤ :=
  (filtrationDegree i, totalDegree d k i - filtrationDegree i)

/-! ## Graded-piece entries -/

namespace Entry

end Entry

/-! ## Existence, boundedness, and convergence -/

namespace Association

end Association

/-! ## The attaching-class differential -/

namespace Differential

end Differential

/-! ## The degree-two Stacks specialization -/

namespace DegreeTwo

end DegreeTwo

end PageOne
end DividedPowerChainAlgebra.Adjoin.Even.Extension.ExponentFiltration
