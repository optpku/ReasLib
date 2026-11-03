/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.OneCell
public import ReasLib.CategoryTheory.Fibered.Stack.InGroupoidsOver.Hom.Construction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Torsor.SheafCategory
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Torsor.Category

/-!
# Viewing algebraic-space torsors as sheaf torsors

The comparison 1-morphism of stacks sending an fppf `G_U`-torsor to the
same object viewed as an fppf sheaf.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite
open AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.GroupAlgebraicSpace
open CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.GroupAlgebraicSpace.Classifying

variable {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupAlgebraicSpace B)

open Torsors SheafTorsors

/-- A scheme-valued point of the total space of an action `X` over `V → U`. -/
structure RelativePoint {U : Over S} {b : ofOver U ⟶ B}
    (X : Action (baseChange G b)) (V : Over U.left) where
  /-- The underlying point of the total space of `X`. -/
  val : X.X.left.functorOfPoints.obj (op ((Over.map U.hom).obj V))
  /-- The point lies over `V → U`. -/
  over_U :
    X.X.hom.app (op ((Over.map U.hom).obj V)) val =
      yonedaEquiv (ofOverMap (overMapHom V))

/-- Assemble a relative point from an absolute functor-of-points value lying
over `V → U`. -/
def RelativePoint.ofVal {U : Over S} {b : ofOver U ⟶ B}
    {X : Action (baseChange G b)} {V : Over U.left}
    (val : X.X.left.functorOfPoints.obj (op ((Over.map U.hom).obj V)))
    (over_U :
      X.X.hom.app (op ((Over.map U.hom).obj V)) val =
        yonedaEquiv (ofOverMap (overMapHom V))) :
    RelativePoint G X V where
  val := val
  over_U := over_U

end AlgebraicGeometry.GroupAlgebraicSpace.Classifying
