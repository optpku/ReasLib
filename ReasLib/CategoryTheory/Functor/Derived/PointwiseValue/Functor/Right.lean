/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Functor.Derived.PointwiseValue.Right
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Functor of Pointwise Right-Derived Values

When pointwise right-derived values exist everywhere, their canonical maps assemble into a
functor independently of a chosen total derived functor.
-/

noncomputable section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor.RightDerived.Value

variable {C : Type u₁} {D : Type u₂}
  [Category.{v₁} C] [Category.{v₂} D]

/-- Pointwise right-derived values and their canonical maps, assembled into a functor when they
exist at every source object. -/
@[stacks 05SA]
noncomputable def functor (F : C ⥤ D) (S : MorphismProperty C)
    [F.HasPointwiseRightDerivedFunctor S] : C ⥤ D where
  obj X := obj F S X
  map f := map F S f
  map_id X := map_id F S X
  map_comp f g := map_comp F S f g

namespace functor

end functor

end CategoryTheory.Functor.RightDerived.Value
