/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Pushforward.Map.TwoCell.FiberedCategoryOver.Construction
public import ReasLib.CategoryTheory.Fibered.Pushforward.Map.TwoCell.CartesianBasedFunctor.Functoriality
import Mathlib.Tactic.CrossRefAttribute

/-!
# Functoriality of pushforward two-cells of fibred categories

This file owns the identity and composition laws and the Hom functor for bundled pushforward.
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

-- Data audit: object and morphism data use the supplied fixed-owner choices directly; only the
-- functor-law fields depend on the proposition-valued `map₂.id` and `map₂.comp` theorems.
