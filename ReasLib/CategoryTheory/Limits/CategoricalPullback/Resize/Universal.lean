/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Limits.CategoricalPullback.Resize.Basic
public import ReasLib.CategoryTheory.Bicategory.Limits.Bilimit.Lift

/-!
# Test categories for resized categorical pullbacks

Given a square commuting up to natural isomorphism over two functors with a common codomain,
the square induces a comparison functor from its apex to the explicit categorical pullback.
An equivalence from the apex to that pullback whose forward functor is naturally isomorphic
to the comparison can be adjusted to have the comparison as its forward functor.

The resized copies of the apex and the explicit pullback give test objects in `Cat`
at a common universe level.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Bicategory
open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans
open scoped CategoryTheory.Limits.CategoricalPullback

noncomputable section
universe vA uA vB uB vC uC vX uX

namespace CategoryTheory.Limits.CategoricalPullback.CatCommSqOver.Resized

variable {A : Type uA} [Category.{vA} A]
variable {B : Type uB} [Category.{vB} B]
variable {C : Type uC} [Category.{vC} C]
variable {X : Type uX} [Category.{vX} X]
variable {F : A ⥤ C} {G : B ⥤ C}
variable (P : CatCommSqOver F G X)

variable (W : Cat.{max vA uA vB uB vC uC vX uX, max vA uA vB uB vC uC vX uX})

/-- The supplied comparison equivalence is normalized to the prescribed forward functor. -/
def normalizedEquivalence (e : X ≌ F ⊡ G) (α : e.functor ≅ P.comparison) : X ≌ F ⊡ G :=
  e.changeFunctor α

/-- The common-universe test category for the original explicit pullback. -/
abbrev pullbackTest (P : CatCommSqOver F G X) :=
  Cat.of (AsSmall.{max vA uA vB uB vC uC vX uX} (F ⊡ G))

/-- The common-universe test category for the original square apex. -/
abbrev apexTest (P : CatCommSqOver F G X) := Cat.of (AsSmall.{max vA uA vB uB vC uC vX uX} X)

end CategoryTheory.Limits.CategoricalPullback.CatCommSqOver.Resized

end
