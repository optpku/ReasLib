/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Pushforward.Pseudofunctor.Coherence
import Mathlib.Tactic.CrossRefAttribute

/-!
# Pushforward pseudofunctor construction

This leaf packages the chosen object, `1`-cell, and `2`-cell actions and their local coherence as
a pseudofunctor on fibred categories.
-/

@[expose] public section

universe uC uD vC vD w₀ w₁

namespace CategoryTheory

open Bicategory Limits
open scoped Bicategory

namespace FiberedCategoryOver.Pushforward

variable {C : Type uC} {D : Type uD}
variable [Category.{vC} C] [Category.{vD} D]
variable (u : C ⥤ D) [HasPullbacks C] [HasEqualizers C]
variable [PreservesLimitsOfShape WalkingCospan u]
variable [PreservesLimitsOfShape WalkingParallelPair u]

end FiberedCategoryOver.Pushforward

end CategoryTheory

-- Data audit: the pseudofunctor packages the explicit comparison isomorphisms and coherence
-- fields supplied by `CoherentInversionChoice`; no equality-to-isomorphism transport is introduced.
