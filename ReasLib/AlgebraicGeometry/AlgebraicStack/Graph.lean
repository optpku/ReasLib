/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Separation
public import ReasLib.AlgebraicGeometry.GroupoidsOver.LocallyOfFiniteType
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.Cone
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.Bilimit.Lift
public import ReasLib.CategoryTheory.Fibered.TwoFibreProduct.FullSubbicategory.Bilimit

/-!
# Graph of a morphism of algebraic stacks over a base

A 1-morphism `g : X ⟶ Y` of groupoid fibrations over `T`, together with a
2-isomorphism `g ≫ y ≅ x`, determines a pseudo-pullback cone with legs `𝟙 X`
and `g`. Its universal lift into `TwoFibreProduct.apex x y` is the graph
`X ⟶ X ×_T Y`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open Bicategory
open FiberedCategoryOver.Groupoids
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

/-- The pairing of the identity of `X` with `g : X ⟶ Y` as a pseudo-pullback
cone over the structure morphisms `x : X ⟶ T` and `y : Y ⟶ T`, using the given
2-isomorphism `hg : g ≫ y ≅ x`. -/
def graphCone {S : Scheme.{u}} {X Y T : GroupoidsOver S}
    (x : X ⟶ T) (y : Y ⟶ T) (g : X ⟶ Y) (hg : g ≫ y ≅ x) :
    PseudoPullbackCone x y where
  pt := X
  fst := 𝟙 X
  snd := g
  iso := λ_ x ≪≫ hg.symm

end AlgebraicGeometry.AlgebraicStack

namespace AlgebraicGeometry.Groupoids.Hom

namespace LocallyOfFiniteType

end LocallyOfFiniteType

end AlgebraicGeometry.Groupoids.Hom

namespace AlgebraicGeometry.AlgebraicStack

end AlgebraicGeometry.AlgebraicStack
