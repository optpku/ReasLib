/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.BaseChange.SpecMap
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SchemeRealization

/-!
# Base change of an algebraic space to the maximal-ideal-adic completion

For a local ring `A`, the spectrum of the `m`-adic completion of `A` is an
algebraic space over `Spec(A)`, and an algebraic space `X` over `Spec(A)` may
be pulled back along this morphism.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits IsLocalRing

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- The spectrum of the `m`-adic completion of `A`, as an algebraic space over
`Spec(A)`. -/
abbrev specAdicCompletion (A : Type u) [CommRing A] [IsLocalRing A] :
    AlgebraicSpace (Spec (.of A)) :=
  ofOver (Over.mk (Scheme.AffineBaseChange.specMap A (AdicCompletion (maximalIdeal A) A)))

/-- `specAdicCompletion A` is `ofOver` of `Spec(A^∧)` over `Spec(A)`. -/
theorem specAdicCompletion_eq (A : Type u) [CommRing A] [IsLocalRing A] :
    specAdicCompletion A = ofOver (Over.mk (Scheme.AffineBaseChange.specMap A (AdicCompletion (maximalIdeal A) A))) :=
  rfl

/-- The structure morphism `Spec(A^∧) ⟶ Spec(A)` of algebraic spaces over
`Spec(A)`. -/
def specAdicCompletionHom (A : Type u) [CommRing A] [IsLocalRing A] :
    specAdicCompletion A ⟶ ofOver (Over.mk (𝟙 (Spec (.of A)))) :=
  ofOverHomMk (Scheme.AffineBaseChange.specMap A (AdicCompletion (maximalIdeal A) A))
    (Category.comp_id (Scheme.AffineBaseChange.specMap A (AdicCompletion (maximalIdeal A) A)))

/-- `specAdicCompletionHom A` is `ofOverHomMk` of the scheme morphism
`Spec(A^∧) ⟶ Spec(A)`. -/
theorem specAdicCompletionHom_eq (A : Type u) [CommRing A] [IsLocalRing A] :
    specAdicCompletionHom A =
      ofOverHomMk (Scheme.AffineBaseChange.specMap A (AdicCompletion (maximalIdeal A) A))
        (Category.comp_id (Scheme.AffineBaseChange.specMap A (AdicCompletion (maximalIdeal A) A))) :=
  rfl

namespace completionBaseChange

end completionBaseChange

end AlgebraicGeometry.AlgebraicSpace
