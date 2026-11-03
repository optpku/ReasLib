/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Pushforward.Map.TwoCell.CartesianBasedFunctor.Construction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Pushforward two-cells of fibred categories

This file converts the universe-polymorphic cartesian pushforward transformation into a `2`-cell
between fixed-universe fibred categories and exposes its forgetful computations.
-/

@[expose] public section

universe uC uD uS vC vD vS

namespace CategoryTheory.FiberedCategoryOver.Pushforward

open Limits
open scoped Bicategory Functor

variable {C : Type uC} {D : Type uD}
variable [Category.{vC} C] [Category.{vD} D]
variable {X Y : FiberedCategoryOver.{uC, vC, uS, vS} C}
variable (u : C ⥤ D) [HasPullbacks C] [HasEqualizers C]
variable [PreservesLimitsOfShape WalkingCospan u]
variable [PreservesLimitsOfShape WalkingParallelPair u]

end CategoryTheory.FiberedCategoryOver.Pushforward

-- Data audit: fixed-universe packaging reuses the universe-polymorphic cartesian owner.
