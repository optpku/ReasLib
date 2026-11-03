/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Pushforward.Hom.Precompose
import Mathlib.Tactic.CrossRefAttribute

/-!
# Pushforward-pullback on cartesian Hom categories

This leaf restricts unit precomposition to cartesian based functors. Its functor and equivalence
are universe-polymorphic in the two total categories; the fixed `FiberedCategoryOver` bridge is
kept in the later `Hom.Fibered` leaf.
-/

@[expose] public section

universe uC uD vC vD uX vX uY vY

namespace CategoryTheory

open Limits

namespace FiberedCategoryOver.Pushforward

variable {C : Type uC} {D : Type uD}
variable [Category.{vC} C] [Category.{vD} D]

variable (u : C ⥤ D)
variable [HasPullbacks C] [HasEqualizers C]
variable [PreservesLimitsOfShape WalkingCospan u]
variable [PreservesLimitsOfShape WalkingParallelPair u]

namespace CartesianHom

namespace functor

end functor

end CartesianHom

end FiberedCategoryOver.Pushforward

end CategoryTheory
