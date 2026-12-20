/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.EssentialImage
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import Mathlib.CategoryTheory.Sites.Descent.DescentData
public import Mathlib.CategoryTheory.Sites.Descent.DescentDataPrime
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.ChosenPullback

/-!
# Descent in slice categories

This module provides the contravariant pseudofunctor of slice categories and the canonical
essential-image formulation of effective descent.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open CategoryTheory.Limits
open scoped CategoryTheory.Bicategory

universe u v w

namespace CategoryTheory.Over

variable {C : Type u} [Category.{v} C] [Limits.HasPullbacks C]

/-- The two composite arrows underlying associativity give the same slice pullback functor. -/
theorem pullbackAssocFunctorEq
    {X₀ X₁ X₂ X₃ : Cᵒᵖ} (f : X₀ ⟶ X₁) (g : X₁ ⟶ X₂) (h : X₂ ⟶ X₃) :
    (pullback (h.unop ≫ (f ≫ g).unop)).toCatHom =
      (pullback ((g ≫ h).unop ≫ f.unop)).toCatHom := by
  ext
  simp

/-- Pullback along the composite with an identity on the source agrees with pullback. -/
theorem pullbackLeftUnitFunctorEq {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    (pullback (f.unop ≫ (𝟙 X).unop)).toCatHom = (pullback f.unop).toCatHom := by
  ext
  simp

/-- Pullback along the composite with an identity on the target agrees with pullback. -/
theorem pullbackRightUnitFunctorEq {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    (pullback ((𝟙 Y).unop ≫ f.unop)).toCatHom = (pullback f.unop).toCatHom := by
  ext
  simp

variable {I : Type w} {S : C} (X : I → C) (p : ∀ i, X i ⟶ S)

namespace DescentData

namespace Chosen

variable (sq : ∀ i j, ChosenPullback (p i) (p j))
variable (sq₃ : ∀ i j k, ChosenPullback₃ (sq i j) (sq j k) (sq i k))

end Chosen

end DescentData

end CategoryTheory.Over
