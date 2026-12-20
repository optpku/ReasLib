/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Limits.CategoricalPullback.CatCommSqOver

/-!
# Maps of categorical pullbacks

Cospan transformations induce functors between explicit categorical pullbacks. This module owns
the induced functor and its object- and morphism-level computation interface.
-/

@[expose] public section

open CategoryTheory.Limits
open CategoricalPullback
open scoped CategoricalPullback

namespace CategoryTheory

universe v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ v₉
universe u₁ u₂ u₃ u₄ u₅ u₆ u₇ u₈ u₉

variable {X : Type u₁} [Category.{v₁} X]
variable {Y : Type u₂} [Category.{v₂} Y]
variable {Z : Type u₃} [Category.{v₃} Z]
variable {A : Type u₄} [Category.{v₄} A]
variable {B : Type u₅} [Category.{v₅} B]
variable {C : Type u₆} [Category.{v₆} C]

namespace Limits.CategoricalPullback

variable {H : X ⥤ Z} {I : Y ⥤ Z} {F : A ⥤ C} {G : B ⥤ C}

/-- For fixed source and target cospans, cospan transformations act functorially on their
categorical pullbacks. Morphisms between transformations become natural transformations between
the induced functors. -/
def mapFunctor : CatCospanTransform H I F G ⥤ (H ⊡ I ⥤ F ⊡ G) :=
  (CatCommSqOver.transform (H ⊡ I)).flip.obj (catCommSqOver H I) ⋙
    CatCommSqOver.toFunctorToCategoricalPullback F G (H ⊡ I)

/-- The functor between categorical pullbacks induced by a cospan transformation. -/
def map (ψ : CatCospanTransform H I F G) : H ⊡ I ⥤ F ⊡ G :=
  mapFunctor.obj ψ

end Limits.CategoricalPullback

end CategoryTheory

/- Axiom audit: the functor and its induced map are explicit data owners. -/
