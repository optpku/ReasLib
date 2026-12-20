/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.FiberedCategory.BasedCategory
public import Mathlib.CategoryTheory.FiberedCategory.Fiber
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Fiber actions of based functors and transformations

This module records the canonical action of based functors and based natural transformations on
standard fibers, including the hom-category-level fiber functor.
-/

@[expose] public section

namespace CategoryTheory

open BasedCategory
open BasedFunctor
open BasedNatTrans
open Functor.IsHomLift
open scoped Bicategory

universe u v uS uX uY vS vX vY

variable {C : Type u} [Category.{v} C]

namespace BasedFunctor

variable {X : BasedCategory.{vX, uX} C} {Y : BasedCategory.{vY, uY} C}

/-- Regard a total source object as an object of the fiber over the base of its image under a
based functor. -/
def sourceFiberObj (F : X ⥤ᵇ Y) (x : X.obj) :
    X.p.Fiber (Y.p.obj (F.toFunctor.obj x)) :=
  Functor.Fiber.mk (congrFun (congrArg Functor.obj F.w) x).symm

/- Proof strategy: whisker the strict equation `F.w` on the left by the source fiber inclusion,
then compose it with `Functor.Fiber.fiberInclusion_comp_eq_const`. This isolates the only
transport needed by `Functor.Fiber.inducedFunctor`. -/

end BasedFunctor

namespace BasedNatTrans

variable {X : BasedCategory.{vX, uX} C} {Y : BasedCategory.{vY, uY} C}
variable {F G H : X ⥤ᵇ Y}

-- Proof strategy: unfold fiberApp and use the naturality square of η in the total category.

-- Proof strategy: extensionality on components reduces the claim to identity components.

-- Proof strategy: extensionality on components reduces the claim to componentwise composition.

end BasedNatTrans

namespace BasedCategory

end BasedCategory

end CategoryTheory
