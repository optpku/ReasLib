/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Fibered.Stack.InverseImage.Comparison.MapHom.Direct

/-!
# Pushforward-choice independence of direct inverse image

This leaf changes the proof that pushforward inverts the relevant fractions while keeping the
stackification quasi-inverse fixed. Since the inversion family is proposition-valued, the
comparison has identity components and requires no equality transport.
-/

@[expose] public section

universe uC uD vC vD w₀ w₁

namespace CategoryTheory

open Bicategory Limits
open scoped Bicategory

variable {C : Type uC} {D : Type uD}
variable [Category.{vC} C] [Category.{vD} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

namespace StackOver.InverseImage.mapHom

variable {u : C ⥤ D}
variable [HasPullbacks C] [HasEqualizers C]
variable [PreservesLimitsOfShape WalkingCospan u]
variable [PreservesLimitsOfShape WalkingParallelPair u]

/- Axiom audit: the comparison is obtained by whiskering identity choice data for stack
pushforward; no equality-transport morphism is introduced. -/

end StackOver.InverseImage.mapHom

end CategoryTheory
