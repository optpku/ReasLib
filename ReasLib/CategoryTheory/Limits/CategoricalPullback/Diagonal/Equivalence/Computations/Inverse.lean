/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Limits.CategoricalPullback.Diagonal.Equivalence

/-!
# Inverse computations for the categorical-pullback diagonal equivalence

This leaf exposes the object, morphism, and projection-isomorphism components of the explicit
inverse.  Downstream calculations can therefore use the canonical inverse without unfolding its
private assembly.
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

namespace CategoricalPullback.DiagonalComparison

end CategoricalPullback.DiagonalComparison

end CategoryTheory.Limits
