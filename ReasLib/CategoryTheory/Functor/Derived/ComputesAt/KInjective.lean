/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.KInjective.Localization
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.FullyFaithful

@[expose] public section

/-!
# K-Injective Computation of Pointwise Right Derived Values

This leaf turns the K-injective hom-lifting theorem into targetwise full faithfulness of the
canonical quasi-isomorphism localization.  The neutral endpoint API then supplies the terminal
identity denominator and the pointwise right-derived computation criterion.
-/

open CategoryTheory Limits ComplexShape

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor.KInjective

variable {𝒜 : Type u₁} {𝒟' : Type u₂}
  [Category.{v₁} 𝒜] [Abelian 𝒜] [Category.{v₂} 𝒟']

end CategoryTheory.Functor.KInjective
