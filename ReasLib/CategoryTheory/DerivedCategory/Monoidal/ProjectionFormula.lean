/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor
import Mathlib.Tactic.CrossRefAttribute

/-!
# Projection formulas for fixed-factor derived tensor products

This file records the objectwise projection-formula property for an adjunction between derived
categories.  It uses the canonical fixed-right derived tensor operation and does not assume that
either derived category has been equipped with a second monoidal presentation.
-/

@[expose] public section

open CategoryTheory.MonoidalCategory ComplexShape
open scoped CategoryTheory.DerivedCategory.DerivedTensor

noncomputable section

universe u₁ v₁ w₁ u₂ v₂ w₂

namespace CategoryTheory.Adjunction

variable {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁]
variable [HasDerivedCategory.{w₁} C₁]
variable [MonoidalCategory C₁] [MonoidalPreadditive C₁]
variable [∀ K L : CochainComplex C₁ ℤ,
  HomologicalComplex.HasMapBifunctor K L (curriedTensor C₁) (up ℤ)]

variable {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂]
variable [HasDerivedCategory.{w₂} C₂]
variable [MonoidalCategory C₂] [MonoidalPreadditive C₂]
variable [∀ K L : CochainComplex C₂ ℤ,
  HomologicalComplex.HasMapBifunctor K L (curriedTensor C₂) (up ℤ)]

variable {L : DerivedCategory C₁ ⥤ DerivedCategory C₂}
variable {R : DerivedCategory C₂ ⥤ DerivedCategory C₁}

end CategoryTheory.Adjunction
