/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.InducedCategory
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.PreRelation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback

/-!
# Groupoids of points of a restricted groupoid

The point groupoid of a restriction is equivalent to the induced point category.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidAlgebraicSpace

/-- The object map on `T`-points induced by the morphism `g : U' ⟶ G.U`. -/
def restrictionObjectMap {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) {U' : Over B} (g : U' ⟶ G.U)
    {T : Over S} (σ : AlgebraicSpace.ofOver T ⟶ B) :
    (Over.mk σ ⟶ U') → G.groupoidPoints σ :=
  fun x ↦ x ≫ g

end AlgebraicGeometry.GroupoidAlgebraicSpace
