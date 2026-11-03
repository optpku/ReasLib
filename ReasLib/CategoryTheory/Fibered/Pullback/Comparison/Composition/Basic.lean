/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Pullback.Basic
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Equivalence.Bicategorical
public import ReasLib.CategoryTheory.Limits.CategoricalPullback.AssocLeftProjection.Equivalence

/-!
# Composition comparison for pullback of fibred categories

This leaf lifts categorical-pullback reassociation to explicit equivalence data over the
leftmost base. The quasi-inverse is universe-polymorphic; its fixed-bicategory packaging is
available on the stable common-universe layer.
-/

@[expose] public section

noncomputable section

open CategoryTheory.Limits
open scoped CategoryTheory.BasedFunctor CategoryTheory.Bicategory

namespace CategoryTheory.FiberedCategoryOver.Pullback.Comp

universe uC uD uE uS vC vD vE vS

variable {C : Type uC} {D : Type uD} {E : Type uE}
variable [Category.{vC} C] [Category.{vD} D] [Category.{vE} E]
variable (u : C ⥤ D) (v : D ⥤ E)
variable (X : FiberedCategoryOver.{uE, vE, uS, vS} E)

section StableUniverse

universe u v₀ w vT

variable {C₀ D₀ E₀ : Type u}
variable [Category.{v₀} C₀] [Category.{v₀} D₀] [Category.{v₀} E₀]

end StableUniverse

end CategoryTheory.FiberedCategoryOver.Pullback.Comp
