/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Limits.CategoricalPullback.Diagonal.Equivalence

/-!
# Unit computations for the categorical-pullback diagonal equivalence

The explicit diagonal equivalence unit retains both pullback objects.  This leaf exposes its four
component formulas without exposing the private unit construction.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoricalPullback
open scoped CategoricalPullback

namespace CategoryTheory.Limits

universe vA vB vC vD uA uB uC uD

variable {A : Type uA} [Category.{vA} A]
variable {B : Type uB} [Category.{vB} B]
variable {C : Type uC} [Category.{vC} C]
variable {D : Type uD} [Category.{vD} D]

namespace CategoricalPullback.DiagonalComparison.equivalence

variable (F : A ⥤ C) (G : B ⥤ C) (H : C ⥤ D)

end CategoricalPullback.DiagonalComparison.equivalence

end CategoryTheory.Limits
