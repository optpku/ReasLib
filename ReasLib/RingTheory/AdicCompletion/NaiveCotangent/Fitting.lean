/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import ReasLib.RingTheory.AdicCompletion.NaiveCotangent.Jacobian
public import ReasLib.LinearAlgebra.Matrix.MinorIdeal.Basic
public import ReasLib.RingTheory.FittingIdeal.BaseChange
public import ReasLib.RingTheory.FittingIdeal.Basic

/-!
# Completed Jacobian and Cramer ideals

A completed polynomial presentation has a generator-indexed Jacobian matrix,
a Jacobian ideal given by the zeroth Fitting ideal of its degree-zero
cotangent homology, and a Cramer ideal obtained by extending the kernel's
Fitting ideal to the quotient algebra.
-/

open scoped FittingIdeal

@[expose] public section

noncomputable section

universe u

namespace Algebra.NaiveCotangent.Adic
namespace Presentation

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable {I : Ideal A} {ι : Type u}

/-- The Jacobian matrix in `B` of a family of kernel elements, with rows indexed
by the family and columns indexed by the completed variables. -/
def jacobianMatrix (P : Presentation A B I ι) {κ : Type u} (fs : κ → P.ker) :
    Matrix κ ι B :=
  fun j i ↦ jacobianOnKer P (fs j) i

/-- The Jacobian ideal of a finite completed presentation, as
`Fit_0` of homological degree-zero homology of `naiveCotangent I P`. -/
def jacobianIdeal [Fintype ι] (P : Presentation A B I ι) : Ideal B :=
  fittingIdeal B ((naiveCotangent I P).homology 0 : Type u) 0

/-- The Cramer ideal of a finite completed presentation: the image in `B` of
`Fit_r(P.ker)` as a module over `polynomialCompletion A I ι`, where
`r = Fintype.card ι`. -/
def cramerIdeal [Fintype ι] (P : Presentation A B I ι) : Ideal B :=
  Ideal.map P.toAlgHom.toRingHom
    (fittingIdeal (polynomialCompletion A I ι) P.ker (Fintype.card ι))

end Presentation
end Algebra.NaiveCotangent.Adic
