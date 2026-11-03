/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Simplicial.AugmentationAbelian

/-!
# Inverse image of abelian sheaves along an augmentation

The total inverse image `a⁻¹` of an augmentation towards a site `D` on sheaves of
abelian groups, assembled from the stage pullbacks `a_n⁻¹`, together with the
induced functor on `D(D)`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open Functor
open scoped Simplicial

noncomputable section

universe u v w

namespace CategoryTheory.SimplicialSites

variable (C : SimplexCategory ⥤ Cat.{v, u}) (J : ∀ n, Precoverage (C.obj n))
variable {D : Type u} [Category.{v} D] (K : Precoverage D)
variable (u0 : D ⥤ C.obj ⦋0⦌)
variable [HasWeakSheafify K.toGrothendieck (Type w)]
variable [∀ n, HasWeakSheafify (J n).toGrothendieck (Type w)]

variable [∀ P : Dᵒᵖ ⥤ Type w, u0.op.HasLeftKanExtension P]
variable [∀ (n : SimplexCategory) (P : Dᵒᵖ ⥤ Type w),
    (IsAugmentation.stageFunctor C u0 n).op.HasLeftKanExtension P]
variable [∀ (m n : SimplexCategory) (φ : m ⟶ n) (P : (C.obj m)ᵒᵖ ⥤ Type w),
    ((C.map φ).toFunctor).op.HasLeftKanExtension P]
variable [h_morphism : IsMorphismDiagram C J]
variable [h_aug : IsAugmentation C J K u0]
variable [∀ n, HasWeakSheafify (J n).toGrothendieck AddCommGrpCat.{w}]
variable [∀ (n : SimplexCategory) (P : Dᵒᵖ ⥤ AddCommGrpCat.{w}),
    (IsAugmentation.stageFunctor C u0 n).op.HasLeftKanExtension P]
variable [∀ (m n : SimplexCategory) (φ : m ⟶ n) (P : (C.obj m)ᵒᵖ ⥤ AddCommGrpCat.{w}),
    ((C.map φ).toFunctor).op.HasLeftKanExtension P]

/- Stage inverse image `a_n⁻¹` of abelian sheaves, i.e. sheaf pullback along the
common composite `u_n`. -/

/- Inverse-image form of `a_m ∘ f_φ = a_n` on abelian sheaves. -/

/- Pushforward-form transition `a_m⁻¹ G ⟶ (f_φ)_* a_n⁻¹ G` of the abelian inverse-image
system. -/

/- Restriction of the assembled abelian inverse image along a total-category morphism
`(φ, g) : U ⟶ V`. -/

/- The assembled abelian presheaf on `C_total` whose value at `U` is `a_{deg U}⁻¹ G` at
`obj U`. -/

/- Inverse image `a⁻¹` of abelian sheaves along the total augmentation morphism. -/

/- Sections of `a⁻¹ G` over `U` are the sections of `a_{deg U}⁻¹ G` over `obj U`. -/

/- Inverse image of abelian sheaves along the total augmentation is additive. -/

/- Inverse image of abelian sheaves along the total augmentation preserves finite limits. -/

/- Inverse image of abelian sheaves along the total augmentation preserves finite colimits. -/

variable [HasSheafify K.toGrothendieck AddCommGrpCat.{w}]

variable [∀ n, HasSheafify (J n).toGrothendieck AddCommGrpCat.{w}]

/- Inverse image `a⁻¹` of objects of `D(D)` along the total augmentation morphism. -/

end CategoryTheory.SimplicialSites
