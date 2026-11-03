/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.DescentData.FiberedCategoryOver.Action
public import ReasLib.CategoryTheory.Sites.Descent.IndexedFunctor.DescentData.PullFunctor

/-!
# Family pullback and descent-data actions of fibred-category morphisms

This module provides the comparison between descent-data transport by a fibred-category
morphism and pullback along a map of indexing families.
-/

@[expose] public section

universe t t' uC vC uS₁ vS₁

namespace CategoryTheory

open Functor Opposite
open scoped CategoryTheory.Bicategory

namespace FiberedCategoryOver.Descent

variable {C : Type uC} [Category.{vC} C]
variable {A B : FiberedCategoryOver.{uC, vC, uS₁, vS₁} C}
variable {ι : Type t} {S : C} {X : ι → C} (a : ∀ i, X i ⟶ S)

section PullFunctor

variable {ι' : Type t'} {S' : C} {X' : ι' → C}
variable (a' : ∀ j, X' j ⟶ S')
variable {α : ι' → ι} {p : S' ⟶ S}
variable {p' : ∀ j, X' j ⟶ X (α j)}
variable (w : ∀ j, p' j ≫ a (α j) = a' j ≫ p)

end PullFunctor

end FiberedCategoryOver.Descent

end CategoryTheory
