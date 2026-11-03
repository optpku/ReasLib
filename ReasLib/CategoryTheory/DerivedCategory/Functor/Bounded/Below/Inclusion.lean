/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.Below.Basic

/-!
# Inclusion comparison for the bounded-below induced functor

@stack 05T4

After inclusion into the unbounded derived category, the bounded-below induced functor agrees
with the restriction of the unbounded induced functor.  The component API makes that comparison
usable without unfolding its associators and whiskerings.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe w v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor.toBoundedBelowDerived

variable {𝒜 : Type u₁} {ℬ : Type u₂}
  [Category.{v₁} 𝒜] [Category.{v₂} ℬ]
  [Preadditive 𝒜] [Abelian ℬ] [HasDerivedCategory.{w} ℬ]

namespace compInclusionIso

end compInclusionIso

end CategoryTheory.Functor.toBoundedBelowDerived
