/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.Acyclic.Comparison
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.Acyclic.Characterization.Left
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.Properties
public import ReasLib.CategoryTheory.Functor.Derived.RightDerived
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Vanishing Characterizations of Derived-Acyclic Objects

This umbrella exposes the left- and right-derived vanishing criteria.  The declarations below
own the right-derived half; the public left-derived dual is provided by `Characterization.Left`.
Bounded derived functors are integer indexed, while ordinary derived functors are naturally
indexed by `ℕ`.
-/

open CategoryTheory
open CategoryTheory.Limits
open ComplexShape

noncomputable section

universe w v₁ v₂ u₁ u₂

namespace CategoryTheory

namespace Functor

section BoundedBelowVanishes

variable {𝒜 : Type u₁} {ℬ : Type u₂}
  [Category.{v₁} 𝒜] [Category.{v₂} ℬ]
  [Abelian 𝒜] [Abelian ℬ]
  [HasDerivedCategory.{w} 𝒜] [HasDerivedCategory.{w} ℬ]

/-- Stacks 015C: all strictly positive bounded-below right-derived degrees of
`RF` vanish on `A`. -/
@[stacks 015C]
abbrev RightDerived.Bounded.Vanishes.aboveZero
    (RF : DerivedCategory.Plus 𝒜 ⥤ DerivedCategory.Plus ℬ) (A : 𝒜) : Prop :=
  ∀ ⦃i : ℤ⦄, 0 < i → IsZero ((Functor.RightDerived.degree RF i).obj A)

end BoundedBelowVanishes

section BoundedBelow

variable {𝒜 : Type u₁} {ℬ : Type u₂}
  [Category.{v₁} 𝒜] [Category.{v₂} ℬ]
  [Abelian 𝒜] [Abelian ℬ]
  [HasDerivedCategory.{w} 𝒜] [HasDerivedCategory.{w} ℬ]
  (F : 𝒜 ⥤ ℬ) [F.Additive]
  [(𝟭 𝒜).toBoundedBelowDerived.IsLocalization
    (HomotopyCategory.Plus.quasiIso 𝒜)]
  (RF : DerivedCategory.Plus 𝒜 ⥤ DerivedCategory.Plus ℬ)
  (α : F.toBoundedBelowDerived ⟶ DerivedCategory.Plus.Qh ⋙ RF)
  [RF.IsRightDerivedFunctor α (HomotopyCategory.Plus.quasiIso 𝒜)]

end BoundedBelow

section RightDerivedVanishes

variable {𝒜 : Type u₁} {ℬ : Type u₂}
  [Category.{v₁} 𝒜] [Category.{v₂} ℬ]
  [Abelian 𝒜] [Abelian ℬ]
  [HasDerivedCategory.{w} 𝒜] [HasDerivedCategory.{w} ℬ]
  (F : 𝒜 ⥤ ℬ) [F.Additive] [HasInjectiveResolutions 𝒜]

/-- Stacks 015C: all strictly positive ordinary right-derived degrees of `F`
vanish on `A`. -/
@[stacks 015C]
abbrev RightDerived.Vanishes.aboveZero (A : 𝒜) : Prop :=
  ∀ n : ℕ, IsZero ((F.rightDerived (n + 1)).obj A)

end RightDerivedVanishes

section Unbounded

variable {𝒜 : Type u₁} {ℬ : Type u₂}
  [Category.{v₁} 𝒜] [Category.{v₂} ℬ]
  [Abelian 𝒜] [Abelian ℬ]
  [HasDerivedCategory.{w} 𝒜] [HasDerivedCategory.{w} ℬ]
  (F : 𝒜 ⥤ ℬ) [F.Additive] [HasInjectiveResolutions 𝒜]

end Unbounded

end Functor

end CategoryTheory
