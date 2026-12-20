/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Functor.FullyFaithful
import Mathlib.Tactic.CrossRefAttribute

/-!
# Pointwise fullness of functors

This file isolates the property that one specified morphism lies in the image of a functor on
morphisms.  It is the pointwise form of `Functor.Full` and is useful when fullness holds only
locally or for a distinguished family of morphisms.
-/

@[expose] public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
variable {F G : C ⥤ D} {X Y Z : C}

/-- A morphism between objects in the image of `F` has a preimage under `F.map`. -/
@[stacks 01BL "pointwise fullness"]
def HasPreimage (F : C ⥤ D) {X Y : C} (f : F.obj X ⟶ F.obj Y) : Prop :=
  ∃ g : X ⟶ Y, F.map g = f

namespace HasPreimage

end HasPreimage

end CategoryTheory.Functor
