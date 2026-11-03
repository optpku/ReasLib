/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Category.ULift
public import Mathlib.CategoryTheory.Elements
public import Mathlib.CategoryTheory.Yoneda
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Picard.FiberIsoClasses
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Picard.Stack
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CohStack.Representable

/-!
# Structure morphism of the Picard stack

The forgetful 1-morphism `Pic_{X/B} ⟶ B` in the Hom-universe of
`Classifying.toGroupoids`, sending a triple `(T, g, L)` to the functor-of-points
element of `g : T ⟶ B`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Opposite
open AlgebraicGeometry.GroupScheme
open FiberedCategoryOver.Groupoids
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Picard

variable {S : Scheme.{u}} {X B : AlgebraicSpace S}

/-- The functor-of-points section of a morphism of algebraic spaces from a
scheme over `S`. -/
def functorOfPointsSection {T : Over S} (φ : ofOver T ⟶ B) :
    B.functorOfPoints.obj (op T) :=
  yonedaEquiv (φ : yoneda.obj T ⟶ B.functorOfPoints)

end AlgebraicGeometry.AlgebraicSpace.Picard
