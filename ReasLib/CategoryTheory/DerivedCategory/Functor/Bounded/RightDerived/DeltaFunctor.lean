/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.Comparison
public import ReasLib.CategoryTheory.Pretriangulated.DeltaFunctor.Cohomological.Naturality
public import ReasLib.CategoryTheory.Pretriangulated.DeltaFunctor.Composition
public import ReasLib.CategoryTheory.Pretriangulated.DeltaFunctor.Transport
public import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Delta Functors for Bounded-Below Right Derived Functors

This leaf turns the localization-model degree-zero embedding into a
pretriangulated delta functor and then into the cohomological delta functor
whose degree-`n` term is the bounded-below right derived functor.
-/

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.ObjectProperty
open CategoryTheory.Pretriangulated
open ComplexShape
open scoped CategoryTheory

noncomputable section

universe w v₁ v₂ u₁ u₂

namespace CategoryTheory

namespace DerivedCategory.Plus.singleFunctor.fromHomotopy

section

variable (𝒜 : Type u₁) [Category.{v₁} 𝒜] [Abelian 𝒜] [HasDerivedCategory.{w} 𝒜]

end

end DerivedCategory.Plus.singleFunctor.fromHomotopy

namespace DerivedCategory.Plus.singleFunctor

variable (𝒜 : Type u₁) [Category.{v₁} 𝒜] [Abelian 𝒜] [HasDerivedCategory.{w} 𝒜]

end DerivedCategory.Plus.singleFunctor

namespace Functor

section

variable {𝒜 : Type u₁} {ℬ : Type u₂}
  [Category.{v₁} 𝒜] [Category.{v₂} ℬ]
  [Abelian 𝒜] [Abelian ℬ]
  [HasDerivedCategory.{w} 𝒜] [HasDerivedCategory.{w} ℬ]
  (RF : DerivedCategory.Plus 𝒜 ⥤ DerivedCategory.Plus ℬ)
  [RF.CommShift ℤ] [RF.IsTriangulated]

end

end Functor

section

variable {𝒜 : Type u₁} {ℬ : Type u₂}
  [Category.{v₁} 𝒜] [Category.{v₂} ℬ]
  [Abelian 𝒜] [Abelian ℬ]
  [HasDerivedCategory.{w} 𝒜] [HasDerivedCategory.{w} ℬ]
  (RF : DerivedCategory.Plus 𝒜 ⥤ DerivedCategory.Plus ℬ)
  [RF.CommShift ℤ] [RF.IsTriangulated]

end

end CategoryTheory
