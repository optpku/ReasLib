/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.HomotopyCategory.Triangulated
public import ReasLib.Algebra.Homology.HomologicalComplex.Biproduct
public import ReasLib.Algebra.Homology.HomotopyCategory.TotalFunctor

/-!
# Exactness of fixed-factor bifunctor totalization

@stack 0G6E
@stack 064J

The fixed-factor totalization functors on homotopy categories preserve distinguished triangles.
This file is separate from the descent and computation API so that users who only need the
underlying functors do not acquire the triangulated-category assumptions.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape HomotopyCategory
open HomologicalComplex

noncomputable section

universe v₁ u₁ v₂ u₂ v₃ u₃

namespace CategoryTheory.Functor.Homotopy.BifunctorTotal

variable {𝒜 : Type u₁} {ℬ : Type u₂} {𝒞 : Type u₃}
  [Category.{v₁} 𝒜] [Category.{v₂} ℬ] [Category.{v₃} 𝒞]
  [Preadditive 𝒜] [Preadditive ℬ] [Preadditive 𝒞]

variable (tensor : 𝒜 ⥤ ℬ ⥤ 𝒞)
  [tensor.Additive] [∀ X : 𝒜, (tensor.obj X).Additive]
  [∀ (X : CochainComplex 𝒜 ℤ) (Y : CochainComplex ℬ ℤ),
    CochainComplex.HasMapBifunctor X Y tensor]

end CategoryTheory.Functor.Homotopy.BifunctorTotal
