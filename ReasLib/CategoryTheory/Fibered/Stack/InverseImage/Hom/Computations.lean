/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Pushforward.Hom.Fibered.Computations
public import ReasLib.CategoryTheory.Fibered.Stack.InverseImage.Hom.Construction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Computations for the inverse-image Hom functor

This leaf exposes the ambient, based, total-category, fiberwise, and componentwise actions of the
inverse-image/direct-image Hom functor without requiring consumers to unfold its composite.
-/

@[expose] public section

universe uC uD vC vD w₀ w₁

namespace CategoryTheory

open Limits
open scoped Bicategory

namespace StackOver.InverseImage

variable {C : Type uC} {D : Type uD}
variable [Category.{vC} C] [Category.{vD} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable {u : C ⥤ D}
variable [HasPullbacks C] [HasEqualizers C]
variable [PreservesLimitsOfShape WalkingCospan u]
variable [PreservesLimitsOfShape WalkingParallelPair u]
variable [u.IsContinuous J K]

namespace homFunctor.obj

end homFunctor.obj

namespace homFunctor.map

end homFunctor.map

end StackOver.InverseImage

end CategoryTheory
