/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.PresentationInclusion
public import ReasLib.CategoryTheory.Sites.PrecoverageSite
public import stacks_project.Chap66.Lemma_66_18_3_Etale

/-! # Small and spaces étale sites of algebraic spaces

Both exact sites and the actual presentation-to-spaces inclusion are public owners.
The two site representations retain their explicit conversion functor.
-/

@[expose] public section

#check @AlgebraicGeometry.AlgebraicSpace.smallEtaleSite
#check @AlgebraicGeometry.AlgebraicSpace.spacesEtaleSite

namespace AlgebraicGeometry.AlgebraicSpace
open CategoryTheory MorphismProperty
universe u

/-- The small étale site of `X` is the costructured-arrow category of étale morphisms along
`ofOverFunctor`. -/
theorem smallEtaleSite_def {S : Scheme.{u}} (X : AlgebraicSpace S) :
    smallEtaleSite X =
      MorphismProperty.CostructuredArrow (@Etale S) ⊤ (ofOverFunctor S) X :=
  rfl

/-- The structural morphism of an object of the small étale site of `X` is étale. -/
instance etale_smallEtaleSite {S : Scheme.{u}} {X : AlgebraicSpace S} (U : smallEtaleSite X) :
    Etale U.hom :=
  U.prop

/-- The étale site of algebraic spaces over `X` is the étale slice of `Over X`. -/
theorem spacesEtaleSite_def {S : Scheme.{u}} (X : AlgebraicSpace S) :
    spacesEtaleSite X = MorphismProperty.Over (@Etale S) ⊤ X :=
  rfl

/-- The structural morphism of an object of the étale site of algebraic spaces over `X` is
étale. -/
instance etale_spacesEtaleSite {S : Scheme.{u}} {X : AlgebraicSpace S} (U : spacesEtaleSite X) :
    Etale U.hom :=
  U.prop

end AlgebraicGeometry.AlgebraicSpace
