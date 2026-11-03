/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.DescentData.Explicit
public import ReasLib.CategoryTheory.Sites.Descent.IndexedFunctor.DescentData.PullFunctor
public import ReasLib.CategoryTheory.Sites.Descent.IndexedFunctor.DescentData.Properties

/-!
# Change of cleavage for descent data

This module gives the canonical descent-data transport between two cleavages of
the same projection, including its pullback comparison and descent-property
invariance.
-/

@[expose] public section

universe t t' uC vC uS₁ vS₁

namespace CategoryTheory

open Functor Opposite
open scoped CategoryTheory.Bicategory

namespace Functor.Cleavage

variable {C : Type uC} [Category.{vC} C]
variable {E : Type uS₁} [Category.{vS₁} E] {p : E ⥤ C}
variable {ι : Type t} {S : C} {X : ι → C} (a : ∀ i, X i ⟶ S)

namespace Descent.change

section

variable {ι' : Type t'} {S' : C} {X' : ι' → C}
variable (a' : ∀ j, X' j ⟶ S')
variable {α : ι' → ι} {q : S' ⟶ S}
variable {q' : ∀ j, X' j ⟶ X (α j)}
variable (w : ∀ j, q' j ≫ a (α j) = a' j ≫ q)

end

end Descent.change

end Functor.Cleavage

end CategoryTheory
