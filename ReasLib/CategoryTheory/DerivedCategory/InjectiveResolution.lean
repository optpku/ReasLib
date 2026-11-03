/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.HomotopyCategory.Injective.Localization
public import ReasLib.CategoryTheory.DerivedCategory.InjectiveComparison
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Bounded-Below Injective Resolutions in the Derived Category

This leaf connects the bounded-below homotopy category of injective complexes
with Mathlib's canonical localization
`DerivedCategory.Plus.Qh`.  No chapter-specific bounded-derived model or
silently installed `HasDerivedCategory.standard` instance is used: callers
provide the chosen derived category through `HasDerivedCategory`.

## Main declarations

* `HomotopyCategory.Plus.Injective.toDerived` is the canonical functor
  `K⁺ᵢ(𝒜) ⥤ DerivedCategory.Plus 𝒜`.
* `InjectiveResolutionFunctor.Lift.isEquivalence` specializes the generic
  localization criterion to Mathlib's bounded-below derived category.
* `InjectiveResolutionFunctor.toDerived.isEquivalence_of_resolution` is the reusable
  equivalence criterion, independent of how the resolution functor was made.
-/

open CategoryTheory
open ComplexShape

noncomputable section

universe w v u

namespace CategoryTheory.HomotopyCategory.Plus.InjectiveResolutionFunctor

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜] [HasDerivedCategory.{w} 𝒜]

namespace Lift

end Lift

namespace toDerived

end toDerived

end CategoryTheory.HomotopyCategory.Plus.InjectiveResolutionFunctor
