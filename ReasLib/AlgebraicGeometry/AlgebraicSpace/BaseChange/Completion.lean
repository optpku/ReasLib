/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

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

/-- The morphism `Spec(A^∧) ⟶ Spec(A)` induced by the maximal-ideal-adic
completion of a local ring `A`. -/
def specAdicCompletionSchemeHom (A : Type u) [CommRing A] [IsLocalRing A] :
    Spec (.of (AdicCompletion (maximalIdeal A) A)) ⟶ Spec (.of A) :=
  Spec.map (CommRingCat.ofHom (algebraMap A (AdicCompletion (maximalIdeal A) A)))

/-- `specAdicCompletionSchemeHom A` is `Spec.map` of the structure map of the
`m`-adic completion. -/
theorem specAdicCompletionSchemeHom_eq (A : Type u) [CommRing A] [IsLocalRing A] :
    specAdicCompletionSchemeHom A =
      Spec.map (CommRingCat.ofHom
        (algebraMap A (AdicCompletion (maximalIdeal A) A))) :=
  rfl

/-- The spectrum of the `m`-adic completion of `A`, as an algebraic space over
`Spec(A)`. -/
abbrev specAdicCompletion (A : Type u) [CommRing A] [IsLocalRing A] :
    AlgebraicSpace (Spec (.of A)) :=
  ofOver (Over.mk (specAdicCompletionSchemeHom A))

/-- `specAdicCompletion A` is `ofOver` of `Spec(A^∧)` over `Spec(A)`. -/
theorem specAdicCompletion_eq (A : Type u) [CommRing A] [IsLocalRing A] :
    specAdicCompletion A = ofOver (Over.mk (specAdicCompletionSchemeHom A)) :=
  rfl

/-- The structure morphism `Spec(A^∧) ⟶ Spec(A)` of algebraic spaces over
`Spec(A)`. -/
def specAdicCompletionHom (A : Type u) [CommRing A] [IsLocalRing A] :
    specAdicCompletion A ⟶ ofOver (Over.mk (𝟙 (Spec (.of A)))) :=
  ofOverHomMk (specAdicCompletionSchemeHom A)
    (Category.comp_id (specAdicCompletionSchemeHom A))

/-- `specAdicCompletionHom A` is `ofOverHomMk` of the scheme morphism
`Spec(A^∧) ⟶ Spec(A)`. -/
theorem specAdicCompletionHom_eq (A : Type u) [CommRing A] [IsLocalRing A] :
    specAdicCompletionHom A =
      ofOverHomMk (specAdicCompletionSchemeHom A)
        (Category.comp_id (specAdicCompletionSchemeHom A)) :=
  rfl

namespace completionBaseChange

end completionBaseChange

end AlgebraicGeometry.AlgebraicSpace
