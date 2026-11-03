/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod

@[expose] public section

open CategoryTheory

universe v u

namespace CategoryTheory.ModObj

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

end CategoryTheory.ModObj

namespace CategoryTheory.Mod

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  {G : C} [GrpObj G]

/-- A module object is free when the induced action on every type of generalized points is free. -/
class IsFree (X : Mod C G) : Prop where
  /-- For every object `Z`, the induced action of `(Z ⟶ G)` on `(Z ⟶ X.X)` is cancellative. -/
  isCancelSMul (Z : C) : IsCancelSMul (Z ⟶ G) (Z ⟶ X.X)

namespace IsFree

/-- A free action is free on every generalized-point object. -/
instance instIsCancelSMul (X : Mod C G) (Z : C) [IsFree X] :
    IsCancelSMul (Z ⟶ G) (Z ⟶ X.X) :=
  IsFree.isCancelSMul (X := X) Z

end IsFree

/-- Freeness means cancellation on every type of generalized points. -/
theorem isFree_iff (X : Mod C G) :
    IsFree X ↔ ∀ Z : C, IsCancelSMul (Z ⟶ G) (Z ⟶ X.X) := by
  constructor
  · intro hX Z
    exact hX.isCancelSMul Z
  · intro hX
    exact ⟨hX⟩

end CategoryTheory.Mod
