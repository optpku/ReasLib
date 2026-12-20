/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Group
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid

/-! Groupoids in algebraic spaces associated to group algebraic spaces. -/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits
open MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.MonObj

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidAlgebraicSpace

variable {S : Scheme.{u}}

/-- The composition morphism induced by multiplication in a group algebraic space. -/
def groupComposition {B : AlgebraicSpace S} (G : GroupAlgebraicSpace B) :
    pullback (toUnit G.X) (toUnit G.X) ⟶ G.X :=
  lift (pullback.fst (toUnit G.X) (toUnit G.X))
    (pullback.snd (toUnit G.X) (toUnit G.X)) ≫ μ[G.X]

end AlgebraicGeometry.GroupoidAlgebraicSpace
