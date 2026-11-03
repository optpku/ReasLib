/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.HomotopyCategory.Bounded
public import ReasLib.CategoryTheory.DerivedCategory.BoundedLocalization
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Induced
public import Mathlib.Tactic.CrossRefAttribute

/-!
# The bounded-above induced derived functor

@stack 05T4

This leaf records computation, shift, and triangulated API for the canonical functor
`K⁻(𝒜) ⥤ D⁻(ℬ)` induced by an additive functor `𝒜 ⥤ ℬ`.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open scoped CategoryTheory

noncomputable section

universe w v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

variable {𝒜 : Type u₁} {ℬ : Type u₂}
  [Category.{v₁} 𝒜] [Category.{v₂} ℬ]
  [Preadditive 𝒜] [Abelian ℬ] [HasDerivedCategory.{w} ℬ]

namespace toBoundedAboveDerived

end toBoundedAboveDerived

end CategoryTheory.Functor
