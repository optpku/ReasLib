/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Pushforward.Map.TwoCell
import Mathlib.Tactic.CrossRefAttribute

/-!
# Local coherence of pushforward

This leaf records identity, composition, and whiskering formulas for the chosen pushforward
actions. The pseudofunctor packaging is kept in a separate construction owner.
-/

@[expose] public section

universe uC uD vC vD w₀ w₁

namespace CategoryTheory

open Bicategory Limits
open scoped Bicategory

namespace FiberedCategoryOver.Pushforward

variable {C : Type uC} {D : Type uD}
variable [Category.{vC} C] [Category.{vD} D]
variable {X Y Z : FiberedCategoryOver.{uC, vC, w₀, w₁} C}
variable (u : C ⥤ D) [HasPullbacks C] [HasEqualizers C]
variable [PreservesLimitsOfShape WalkingCospan u]
variable [PreservesLimitsOfShape WalkingParallelPair u]

section Hom

variable {u' : C ⥤ D}
variable [PreservesLimitsOfShape WalkingCospan u']
variable [PreservesLimitsOfShape WalkingParallelPair u']

end Hom

namespace CoherentInversionChoice.prelax

end CoherentInversionChoice.prelax

-- Data audit: projection and inversion choices are Prop-valued fields, while `mapId` and `mapComp`
-- are explicit Iso data; only the five bicategorical coherence laws remain proof fields.

end FiberedCategoryOver.Pushforward

end CategoryTheory
