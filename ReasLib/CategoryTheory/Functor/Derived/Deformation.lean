/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Functor.Derived.Model

/-! # Derived functors from augmented replacements

A computation isomorphism for an augmented replacement specifies every universal extension
map. Acyclicity of the augmentation on replacement objects gives uniqueness.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe uC vC uD vD uH vH

namespace CategoryTheory.Functor.LeftDerived.Deformation

variable {C : Type uC} {D : Type uD} {H : Type uH}
  [Category.{vC} C] [Category.{vD} D] [Category.{vH} H]
  (L : C ⥤ D) (W : MorphismProperty C) [L.IsLocalization W]
  (R : C ⥤ C) (η : R ⟶ 𝟭 C) (hη : ∀ A, W (η.app A))
  (F : C ⥤ H) (T : D ⥤ H) (e : L ⋙ T ≅ R ⋙ F)

/-- The computation comparison followed by the image of the replacement augmentation. -/
def counit : L ⋙ T ⟶ F :=
  e.hom ≫ whiskerRight η F ≫ (leftUnitor F).hom

/-- Reverse the localized augmentation, evaluate the supplied comparison on the replacement,
and reverse the computation isomorphism. -/
def extensionLiftOnInput (G : D ⥤ H) (β : L ⋙ G ⟶ F) (A : C) :
    G.obj (L.obj A) ⟶ T.obj (L.obj A) :=
  G.map (Localization.isoOfHom L W (η.app A) (hη A)).inv ≫
    β.app (R.obj A) ≫ (e.app A).inv

variable (hAug : ∀ A, IsIso (F.map (η.app (R.obj A))))

end CategoryTheory.Functor.LeftDerived.Deformation

namespace CategoryTheory.Functor.LeftDerived.Deformation

universe uB vB

/-- A specified terminal extension after precomposition with a localization gives a terminal
extension before precomposition, with exactly the same underlying extension maps. -/
def terminalWitnessOfPrecomp
    {B : Type uB} {C : Type uC} {D : Type uD} {H : Type uH}
    [Category.{vB} B] [Category.{vC} C] [Category.{vD} D] [Category.{vH} H]
    (q : B ⥤ C) (V : MorphismProperty B) [q.IsLocalization V]
    (L : C ⥤ D) (F : C ⥤ H) (T : D ⥤ H) (ε : L ⋙ T ⟶ F)
    (w : (RightExtension.mk T ((associator q L T).hom ≫ whiskerLeft q ε)).IsUniversal) :
    (RightExtension.mk T ε).IsUniversal := by
  let lift (E : RightExtension L F) : E.left ⟶ T :=
    w.lift (RightExtension.mk E.left
      ((associator q L E.left).hom ≫ whiskerLeft q E.hom))
  have fac (E : RightExtension L F) : whiskerLeft L (lift E) ≫ ε = E.hom := by
    apply Localization.natTrans_ext q V
    intro A
    have h := NatTrans.congr_app (w.fac
      (RightExtension.mk E.left
        ((associator q L E.left).hom ≫ whiskerLeft q E.hom))) A
    change (lift E).app (L.obj (q.obj A)) ≫ (𝟙 _ ≫ ε.app (q.obj A)) =
      𝟙 _ ≫ E.hom.app (q.obj A) at h
    change (lift E).app (L.obj (q.obj A)) ≫ ε.app (q.obj A) = E.hom.app (q.obj A)
    simpa only [Category.id_comp] using h
  exact IsTerminal.ofUniqueHom
    (fun E ↦ CostructuredArrow.homMk (lift E) (fac E))
    (fun E m ↦ CostructuredArrow.hom_ext _ _ (by
      apply w.hom_ext
      ext A
      have h := NatTrans.congr_app (CostructuredArrow.w m) (q.obj A)
      have h' := NatTrans.congr_app (fac E) (q.obj A)
      change m.left.app (L.obj (q.obj A)) ≫ ε.app (q.obj A) = E.hom.app (q.obj A) at h
      change (lift E).app (L.obj (q.obj A)) ≫ ε.app (q.obj A) = E.hom.app (q.obj A) at h'
      change m.left.app (L.obj (q.obj A)) ≫ (𝟙 _ ≫ ε.app (q.obj A)) =
        (lift E).app (L.obj (q.obj A)) ≫ (𝟙 _ ≫ ε.app (q.obj A))
      simpa only [Category.id_comp] using h.trans h'.symm))

end CategoryTheory.Functor.LeftDerived.Deformation
