/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Pushforward.Hom.Cartesian
import Mathlib.Tactic.CrossRefAttribute

/-!
# Bundled pushforward-pullback Hom construction

This file transports the universe-polymorphic cartesian Hom comparison to morphisms of bundled
fibered categories. It owns the object action, `2`-cell action, and resulting Hom functor; their
computation, naturality, and equivalence APIs are in focused sibling modules.
-/

@[expose] public section

universe uC uD vC vD w₀ w₁

namespace CategoryTheory

open Limits
open scoped Bicategory

namespace FiberedCategoryOver.Pushforward

variable {C : Type uC} {D : Type uD}
variable [Category.{vC} C] [Category.{vD} D]

variable (u : C ⥤ D)
variable [HasPullbacks C] [HasEqualizers C]
variable [PreservesLimitsOfShape WalkingCospan u]
variable [PreservesLimitsOfShape WalkingParallelPair u]

namespace Hom

end Hom

end FiberedCategoryOver.Pushforward

end CategoryTheory
