/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Fibered.Groupoids.Presheaf.Pullback
public import ReasLib.CategoryTheory.Functor.RightKanExtension.Composition
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
public import Mathlib.CategoryTheory.Adjunction.Mates

/-!
# Presheaf pushforward isomorphisms as mates of inverse-image isomorphisms

The comparison `_p t` is the conjugate of `t^p` along the two right
Kan-extension adjunctions.
-/

@[expose] public section

open CategoryTheory
open scoped Bicategory

universe u v uX vX w

namespace CategoryTheory.FiberedCategoryOver.Groupoids

variable {C : Type u} [Category.{v} C]
variable {X Y Z : FiberedCategoryOver.Groupoids.{u, v, uX, vX} C}

noncomputable section

/-- The presheaf pushforward isomorphism `_p t : _p f ≅ _p g` assigned to a
2-morphism `t : f ⟶ g`, realized as the mate of `t^p` along the two
`ranAdjunction`s. -/
def presheafRanIso {f g : X ⟶ Y} (t : f ⟶ g)
    [∀ F : X.totalᵒᵖ ⥤ Type w, Functor.HasRightKanExtension (toFunctor f).op F]
    [∀ F : X.totalᵒᵖ ⥤ Type w, Functor.HasRightKanExtension (toFunctor g).op F] :
    ((toFunctor f).op.ran : (X.totalᵒᵖ ⥤ Type w) ⥤ (Y.totalᵒᵖ ⥤ Type w)) ≅
      ((toFunctor g).op.ran : (X.totalᵒᵖ ⥤ Type w) ⥤ (Y.totalᵒᵖ ⥤ Type w)) :=
  conjugateIsoEquiv
    ((toFunctor f).op.ranAdjunction (Type w))
    ((toFunctor g).op.ranAdjunction (Type w))
    (presheafInverseImageIso t)

/-- Comparison of pushforward along a composite 1-morphism with the composite of
the individual pushforwards, obtained by conjugating
`presheafInverseImage_compIso` and then applying `ranCompIso`. -/
def presheafRanCompIso (f : X ⟶ Y) (h : Y ⟶ Z)
    [UnivLE.{max uX vX, w}]
    [∀ F : X.totalᵒᵖ ⥤ Type w, Functor.HasRightKanExtension (toFunctor f).op F]
    [∀ F : Y.totalᵒᵖ ⥤ Type w, Functor.HasRightKanExtension (toFunctor h).op F]
    [∀ F : X.totalᵒᵖ ⥤ Type w,
      Functor.HasRightKanExtension ((toFunctor f).op ⋙ (toFunctor h).op) F]
    [∀ F : X.totalᵒᵖ ⥤ Type w,
      Functor.HasRightKanExtension (toFunctor (f ≫ h)).op F] :
    ((toFunctor (f ≫ h)).op.ran :
      (X.totalᵒᵖ ⥤ Type w) ⥤ (Z.totalᵒᵖ ⥤ Type w)) ≅
      ((toFunctor f).op.ran ⋙ (toFunctor h).op.ran :
        (X.totalᵒᵖ ⥤ Type w) ⥤ (Z.totalᵒᵖ ⥤ Type w)) :=
  (conjugateIsoEquiv
      (((toFunctor f).op ⋙ (toFunctor h).op).ranAdjunction (Type w))
      ((toFunctor (f ≫ h)).op.ranAdjunction (Type w))
      (presheafInverseImage_compIso f h (Type w))).symm ≪≫
    Functor.ranCompIso (toFunctor f).op (toFunctor h).op

end

end CategoryTheory.FiberedCategoryOver.Groupoids

