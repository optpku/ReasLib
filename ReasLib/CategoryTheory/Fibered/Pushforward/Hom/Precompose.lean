/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.CategoryOver.CartesianHom
public import ReasLib.CategoryTheory.Fibered.CategoricalPullback.Cartesian
public import ReasLib.CategoryTheory.Fibered.Pullback.Basic
public import ReasLib.CategoryTheory.Fibered.Pushforward.Unit
public import ReasLib.CategoryTheory.Limits.CategoricalPullback.CatCommSqOver
import Mathlib.Tactic.CrossRefAttribute

/-!
# Precomposition with the pushforward unit

This leaf constructs the pushforward-pullback comparison first for arbitrary based functors.
It owns the categorical-pullback square, the induced based functor, and the action on vertical
natural transformations. The cartesian and bundled restrictions live in later leaves.
-/

@[expose] public section

universe uC uD vC vD uX vX uY vY

namespace CategoryTheory

open Limits
open scoped Functor

namespace FiberedCategoryOver.Pushforward

variable {C : Type uC} {D : Type uD}
variable [Category.{vC} C] [Category.{vD} D]

variable (u : C ⥤ D)
variable [HasPullbacks C] [HasEqualizers C]
variable [PreservesLimitsOfShape WalkingCospan u]
variable [PreservesLimitsOfShape WalkingParallelPair u]

namespace Precompose

end Precompose

end FiberedCategoryOver.Pushforward

end CategoryTheory
