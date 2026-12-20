/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Limits
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FunctorOfPoints
public import ReasLib.CategoryTheory.Limits.CategoricalPullback.CatCommSqOver
public import ReasLib.CategoryTheory.Limits.CategoricalPullback.Resize.Universal
public import ReasLib.CategoryTheory.Limits.CategoricalPullback.CostructuredArrow

/-!
# Base change of categories over schemes to an algebraic-space base

For a category equipped with a functor to schemes, this file constructs the category of
objects whose base scheme maps to the algebraic space over `Spec ℤ`.
The owner `categoryBaseChange` keeps this relative category distinct from
`AlgebraicSpace.baseChange`, which pulls an algebraic space back along a scheme morphism.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoricalPullback
open scoped CategoryTheory.Limits.CategoricalPullback

noncomputable section

universe u v w

namespace AlgebraicGeometry.AlgebraicSpace

namespace categoryBaseChange

/-- The functor sending a scheme over `Spec ℤ` to its representable algebraic space. -/
def ofOverFunctor : Over (Spec (.of (ULift.{u} ℤ))) ⥤
    AlgebraicSpace (Spec (.of (ULift.{u} ℤ))) where
  obj := ofOver
  map f := (yoneda.map f : yoneda.obj _ ⟶ yoneda.obj _)
  map_id := by intros; rfl
  map_comp := by intros; rfl

end categoryBaseChange

namespace categoryBaseChange

end categoryBaseChange

end AlgebraicGeometry.AlgebraicSpace
