/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.FiberedCategory.BasedCategory
public import Mathlib.CategoryTheory.EqToHom
public import Mathlib.CategoryTheory.Whiskering
import Mathlib.Tactic.CrossRefAttribute

/-!
# Over-identity equations for based natural transformations

This module gives the bridge between based natural transformations and the textbook global
over-identity equation for their underlying natural transformations.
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

namespace BasedNatTrans

variable {X : BasedCategory.{vX, uX} C} {Y : BasedCategory.{vY, uY} C}
variable {F G : X ⥤ᵇ Y}

/- Proof strategy: apply `IsHomLift.fac` to every component of `η`, reverse the resulting
component equation, and use extensionality for natural transformations. The transports by `F.w`
and `G.w` are exactly the two `eqToHom` factors in the statement. -/

/- Proof strategy: evaluate `overId` at `a`, reverse the component equality, and apply
`IsHomLift.of_fac` using the objectwise projection equalities `F.w_obj a` and `G.w_obj a`. -/

end BasedNatTrans

end CategoryTheory

/- Definition 4.33.9 (Stacks 02XP): the canonical mathlib owner for vertical `2`-morphisms
between based functors. -/
