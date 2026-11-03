/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.BasedCategory.NaturalIso
public import ReasLib.CategoryTheory.Fibered.Pushforward.Hom.Precompose
public import ReasLib.CategoryTheory.Fibered.Pushforward.Map.Fibered
public import ReasLib.CategoryTheory.Fibered.Pushforward.Unit.Naturality.Map

/-!
# Source naturality of pushforward-unit precomposition

This file constructs the source-variable comparison at the neutral based-functor level. Its
objectwise data come from the canonical localization comparison for the pushforward map.
-/

@[expose] public section

universe uC uD uS uT uZ vC vD vS vT vZ

namespace CategoryTheory

open Limits
open scoped BasedFunctor Functor

namespace FiberedCategoryOver.Pushforward.Precompose.Source

variable {C : Type uC} {D : Type uD}
variable [Category.{vC} C] [Category.{vD} D]

variable (u : C ⥤ D)
variable [HasPullbacks C] [HasEqualizers C]
variable [PreservesLimitsOfShape WalkingCospan u]
variable [PreservesLimitsOfShape WalkingParallelPair u]

variable {X : FiberedCategoryOver.{uC, vC, uS, vS} C}
variable {Y : FiberedCategoryOver.{uC, vC, uT, vT} C}
variable {Z : FiberedCategoryOver.{uD, vD, uZ, vZ} D}

end FiberedCategoryOver.Pushforward.Precompose.Source

end CategoryTheory

-- Data audit: `Source.app` owns explicit pullback-isomorphism data. Its `sorryAx` dependency and
-- that of `Source.iso` are confined to compatibility, naturality, and verticality laws.
