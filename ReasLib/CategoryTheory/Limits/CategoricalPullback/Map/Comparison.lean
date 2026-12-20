/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Limits.CategoricalPullback.Map.Basic

/-!
# Identity and composition comparisons for categorical pullback maps

This module owns the canonical natural isomorphisms comparing induced pullback maps with identity
and composition, together with their projection computations.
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

/-- Pullback maps respect composition of cospan transformations up to the canonical natural
isomorphism. -/
def mapCompIso
    {D : Type u₇} {E : Type u₈} {K : Type u₉}
    [Category.{v₇} D] [Category.{v₈} E] [Category.{v₉} K]
    {F' : D ⥤ E} {G' : K ⥤ E}
    (ψ : CatCospanTransform H I F G) (ψ' : CatCospanTransform F G F' G') :
    map (ψ.comp ψ') ≅ map ψ ⋙ map ψ' :=
  (CatCommSqOver.toFunctorToCategoricalPullback F' G' (H ⊡ I)).mapIso
    ((CatCommSqOver.transformObjComp (H ⊡ I) ψ ψ').app
      (catCommSqOver H I))

/-- The pullback map induced by the identity cospan transformation is canonically isomorphic
to the identity functor. -/
def mapIdIso :
    map (CatCospanTransform.id H I) ≅ 𝟭 (H ⊡ I) :=
  (CatCommSqOver.toFunctorToCategoricalPullback H I (H ⊡ I)).mapIso
    ((CatCommSqOver.transformObjId (H ⊡ I) H I).app
      (catCommSqOver H I))

end Limits.CategoricalPullback

end CategoryTheory

/- Axiom audit: identity and composition comparisons are explicit natural isomorphisms. -/
