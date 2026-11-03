/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.Acyclic
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.Canonical
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.DeltaFunctor
public import ReasLib.CategoryTheory.Homology.CohomologicalDeltaFunctor.Effaceable
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Universality of Bounded-Below Right Derived Delta Functors

The two theorems here are the acyclicity-based universal properties of the
cohomological delta functor supplied by the sibling `DeltaFunctor` leaf.
They are separated from the concrete comparison and connecting-morphism data
so users who only need a degreewise functor do not import the universality
layer.
-/

open CategoryTheory
open CategoryTheory.Limits
open ComplexShape
open scoped CategoryTheory

noncomputable section

universe w v₁ v₂ u₁ u₂

namespace CategoryTheory

section

variable {𝒜 : Type u₁} {ℬ : Type u₂}
  [Category.{v₁} 𝒜] [Category.{v₂} ℬ]
  [Abelian 𝒜] [Abelian ℬ]
  [HasDerivedCategory.{w} 𝒜] [HasDerivedCategory.{w} ℬ]
  (F : 𝒜 ⥤ ℬ) [F.Additive] [hF : PreservesFiniteLimits F]
  [hQ : (𝟭 𝒜).toBoundedBelowDerived.IsLocalization
    (HomotopyCategory.Plus.quasiIso 𝒜)]
  (RF : DerivedCategory.Plus 𝒜 ⥤ DerivedCategory.Plus ℬ)
  (α : F.toBoundedBelowDerived ⟶ DerivedCategory.Plus.Qh ⋙ RF)
  [hRF : RF.IsRightDerivedFunctor α (HomotopyCategory.Plus.quasiIso 𝒜)]
  [RF.CommShift ℤ] [RF.IsTriangulated]

include hF hQ α hRF

end

section Canonical

variable {𝒜 : Type u₁} {ℬ : Type u₂}
  [Category.{v₁} 𝒜] [Category.{v₂} ℬ]
  [Abelian 𝒜] [Abelian ℬ]
  [HasDerivedCategory.{w} 𝒜] [HasDerivedCategory.{w} ℬ]
  (F : 𝒜 ⥤ ℬ) [F.Additive] [hF : PreservesFiniteLimits F]
  [hQ : (𝟭 𝒜).toBoundedBelowDerived.IsLocalization
    (HomotopyCategory.Plus.quasiIso 𝒜)]
  [hAcyclic : ObjectProperty.HasMonoEmbedding (Functor.RightAcyclic.Bounded F)]

include hF hQ hAcyclic

end Canonical

section

variable {𝒜 : Type u₁} {ℬ : Type u₂}
  [Category.{v₁} 𝒜] [Category.{v₂} ℬ]
  [Abelian 𝒜] [Abelian ℬ]
  [HasDerivedCategory.{w} 𝒜] [HasDerivedCategory.{w} ℬ]
  (F : 𝒜 ⥤ ℬ) [F.Additive] [hF : PreservesFiniteLimits F]
  [hInjective : HasInjectiveResolutions 𝒜]
  [hRU : (Functor.Homotopy.toDerived F).HasRightDerivedFunctor
    (HomotopyCategory.quasiIso 𝒜 (up ℤ))]
  [hQ : (𝟭 𝒜).toBoundedBelowDerived.IsLocalization
    (HomotopyCategory.Plus.quasiIso 𝒜)]
  (RF : DerivedCategory.Plus 𝒜 ⥤ DerivedCategory.Plus ℬ)
  (α : F.toBoundedBelowDerived ⟶ DerivedCategory.Plus.Qh ⋙ RF)
  [hRF : RF.IsRightDerivedFunctor α (HomotopyCategory.Plus.quasiIso 𝒜)]
  [RF.CommShift ℤ] [RF.IsTriangulated]

include hF hInjective hRU hQ α hRF

end

end CategoryTheory
