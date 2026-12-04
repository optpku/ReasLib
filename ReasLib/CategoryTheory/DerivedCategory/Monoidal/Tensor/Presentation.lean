/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor.Bifunctor
public import ReasLib.Algebra.Homology.CochainComplex.Monoidal.Functor
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

/-!
# Presentations of the derived tensor product

This module re-exports the two-variable derived tensor product, the monoidal comparison maps on
cochain complexes, and the functors on derived categories induced by exact functors. The
two-variable construction derives the tensor bifunctor by localizing at quasi-isomorphisms in both
variables. The cochain comparison relates tensoring after applying an additive monoidal functor
termwise to applying that functor to the totalized tensor product.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits
open CategoryTheory.MonoidalCategory

noncomputable section

namespace CategoryTheory.DerivedCategory.DerivedTensor.Presentation

universe u₁ u₂ v₁ v₂ w₁ w₂

variable {C : Type u₁} [Category.{v₁} C] [Abelian C]
  [HasDerivedCategory.{w₁} C] [MonoidalCategory C] [SymmetricCategory C]
  [MonoidalPreadditive C]
  [∀ A B : GradedObject ℤ C, GradedObject.HasTensor A B]
  [∀ A B D : GradedObject ℤ C, GradedObject.HasGoodTensor₁₂Tensor A B D]
variable [∀ A B D : GradedObject ℤ C, GradedObject.HasGoodTensorTensor₂₃ A B D]
  [∀ A B D E : GradedObject ℤ C, GradedObject.HasTensor₄ObjExt A B D E]
  
  [MonoidalCategory (DerivedCategory C)]

-- Concrete sheaf/cochain tensor specializations require definitional comparison of canonical
-- totalized and localized tensor presentations.

variable {D : Type u₂} [Category.{v₂} D] [Abelian D]
  [HasDerivedCategory.{w₂} D] [MonoidalCategory D] [SymmetricCategory D]
  [MonoidalPreadditive D]
  [∀ A B : GradedObject ℤ D, GradedObject.HasTensor A B]
  [∀ A B E : GradedObject ℤ D, GradedObject.HasGoodTensor₁₂Tensor A B E]
variable [∀ A B E : GradedObject ℤ D, GradedObject.HasGoodTensorTensor₂₃ A B E]
  [∀ A B E G : GradedObject ℤ D, GradedObject.HasTensor₄ObjExt A B E G]
  
  [MonoidalCategory (DerivedCategory D)]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
variable  [Functor.Cochain.HasMappedTensorTotals F]
  [F.mapDerivedCategory.Monoidal]

-- Concrete sheaf/cochain tensor specializations require definitional comparison of canonical
-- totalized and localized tensor presentations.

variable {F}

variable (F)

-- Concrete sheaf/cochain tensor specializations require definitional comparison of canonical
-- totalized and localized tensor presentations.

end CategoryTheory.DerivedCategory.DerivedTensor.Presentation

end
