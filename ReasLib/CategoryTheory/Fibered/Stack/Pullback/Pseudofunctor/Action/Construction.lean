/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Stack.Pullback.Pseudofunctor.Construction

/-!
# Direct action of fixed-base pullback on stacks

This file owns the application-facing `1`-cell, `2`-cell, and hom-functor actions of fixed-base
pullback on stacks.
-/

@[expose] public section

noncomputable section

universe uC uD uS vC vD vS

namespace CategoryTheory.StackOver.Pullback

open CategoryTheory Limits

variable {C : Type uC} {D : Type uD}
variable [Category.{vC} C] [Category.{vD} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable (u : C ⥤ D)
variable [HasPullbacks C] [PreservesLimitsOfShape WalkingCospan u] [u.IsContinuous J K]

/-/ Pullback of a `1`-morphism between stacks along the fixed morphism of sites `u`. -/

end CategoryTheory.StackOver.Pullback
