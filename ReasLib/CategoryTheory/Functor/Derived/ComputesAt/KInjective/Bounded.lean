/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.InjectiveResolution
public import ReasLib.Algebra.Homology.DerivedCategory.KInjective.Bounded.Localization
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.KInjective
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Pointwise Computation by Bounded-Below K-Injectives

This leaf is the bounded-below counterpart of `Functor.KInjective`. It is
formulated directly for the localization of `HomotopyCategory.Plus` at
quasi-isomorphisms, so it does not choose a derived-category model or require
enough injectives. Its endpoint full-faithfulness datum specializes the neutral
terminal-denominator and derived-computation APIs.
-/

open CategoryTheory Limits ComplexShape

noncomputable section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor.KInjective.Bounded

variable {𝒜 : Type u₁} {𝒟 : Type u₂}
  [Category.{v₁} 𝒜] [Abelian 𝒜] [Category.{v₂} 𝒟]

end CategoryTheory.Functor.KInjective.Bounded
