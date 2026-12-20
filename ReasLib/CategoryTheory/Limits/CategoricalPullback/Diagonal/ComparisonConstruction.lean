/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Limits.CategoricalPullback.Diagonal.Basic

/-!
# Construction of the categorical-pullback diagonal comparison

This leaf owns the private square coherence and the resulting ordinary comparison functor.
Projection formulas and the explicit inverse are kept in the corresponding computation and
equivalence leaves.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoricalPullback
open CategoricalPullback.CatCommSqOver
open scoped CategoricalPullback

namespace CategoryTheory.Limits

open Functor

universe vA vB vC vD uA uB uC uD

variable {A : Type uA} [Category.{vA} A]
variable {B : Type uB} [Category.{vB} B]
variable {C : Type uC} [Category.{vC} C]
variable {D : Type uD} [Category.{vD} D]

namespace CategoricalPullback

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace Implementation

/-- The top composite in the diagonal comparison square.

It first postcomposes both pullback legs by `H`, then maps the resulting pullback to the
diagonal self-pullback `H ⊡ H`. -/
private def squareTop
    (F : A ⥤ C) (G : B ⥤ C) (H : C ⥤ D) :
    F ⊡ G ⥤ H ⊡ H :=
  postcompose F G H ⋙ toDiagonal F G H

/-- The bottom composite in the diagonal comparison square.

It remembers the common `C`-object via `toBase F G` and then applies `Δₚ H`. -/
private def squareBottom
    (F : A ⥤ C) (G : B ⥤ C) (H : C ⥤ D) :
    F ⊡ G ⥤ H ⊡ H :=
  toBase F G ⋙ diagonal H

end Implementation

end CategoricalPullback

end CategoryTheory.Limits
