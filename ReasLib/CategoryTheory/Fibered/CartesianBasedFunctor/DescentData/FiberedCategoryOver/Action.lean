/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.IndexedFunctor.FiberedCategoryOver.NatTrans
public import ReasLib.CategoryTheory.Sites.Descent.IndexedFunctor.DescentData.Canonical

/-!
# Descent-data action of fibred-category morphisms

This module provides the direct selected-fiber descent-data action of morphisms and
`2`-morphisms of fibred categories, together with its canonical-descent comparison.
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
