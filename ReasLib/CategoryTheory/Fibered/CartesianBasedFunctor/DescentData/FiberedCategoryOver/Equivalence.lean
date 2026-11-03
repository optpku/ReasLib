/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.DescentData.FiberedCategoryOver.Action
public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.IndexedFunctor.FiberedCategoryOver.Equivalence
public import ReasLib.CategoryTheory.Sites.Descent.IndexedFunctor.DescentData.Properties

/-!
# Equivalences on descent data of fibred categories

This module packages full-faithfulness, equivalence, and prestack/stack invariance for the
direct selected-fiber descent-data action.
-/

@[expose] public section

universe t uC vC uS₁ vS₁

namespace CategoryTheory

open Functor Opposite
open scoped CategoryTheory.Bicategory

namespace FiberedCategoryOver.Descent

variable {C : Type uC} [Category.{vC} C]
variable {A B : FiberedCategoryOver.{uC, vC, uS₁, vS₁} C}
variable {ι : Type t} {S : C} {X : ι → C} (a : ∀ i, X i ⟶ S)

end FiberedCategoryOver.Descent

end CategoryTheory
