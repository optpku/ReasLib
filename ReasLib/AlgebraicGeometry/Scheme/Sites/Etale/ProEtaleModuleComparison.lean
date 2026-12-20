/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.CategoryTheory.Sites.Abelian
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.ProEtaleComparison
public import ReasLib.CategoryTheory.Adjunction.Derived.Bounded
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Bounded
public import ReasLib.CategoryTheory.ObjectProperty.WeakSerre

/-!
# Derived comparison of étale and pro-étale module sheaves

Canonical inverse image on module sheaves and its bounded-below derived action,
with the right-derived direct image and the cohomological essential-image subcategory.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.ObjectProperty

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{u}) (Λ : Type (u + 1)) [Ring Λ]
variable [HasSheafify X.smallEtaleTopology (ModuleCat.{u + 1} Λ)]
variable [HasSheafify (ProEt.topology X) (ModuleCat.{u + 1} Λ)]

/-- Module sheaves on the small pro-étale site form a Grothendieck abelian category. -/
instance proEtModuleSheaf_isGrothendieckAbelian :
    IsGrothendieckAbelian.{u + 1}
      (Sheaf (ProEt.topology X) (ModuleCat.{u + 1} Λ)) := by
  have : (equivSmallModel.{u + 1} X.ProEt).symm.inverse.IsDenseSubsite
      (ProEt.topology X)
      ((equivSmallModel.{u + 1} X.ProEt).inverse.inducedTopology (ProEt.topology X)) :=
    inferInstanceAs ((equivSmallModel.{u + 1} X.ProEt).functor.IsDenseSubsite
      (ProEt.topology X)
      ((equivSmallModel.{u + 1} X.ProEt).inverse.inducedTopology (ProEt.topology X)))
  have : HasSheafify
      ((equivSmallModel.{u + 1} X.ProEt).inverse.inducedTopology (ProEt.topology X))
      (ModuleCat.{u + 1} Λ) :=
    (equivSmallModel.{u + 1} X.ProEt).symm.hasSheafify _ (ProEt.topology X)
      (ModuleCat.{u + 1} Λ)
  exact Sheaf.isGrothendieckAbelian_of_essentiallySmall.{u + 1}
      (ProEt.topology X) (ModuleCat.{u + 1} Λ)

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation of the left Kan extension on module presheaves is a colimit over
the corresponding costructured-arrow category. -/
private def etaleToProEtModuleLanEvaluationIso (Y : X.ProEtᵒᵖ) :
    (etaleToProEt X).op.lan ⋙
      (CategoryTheory.evaluation X.ProEtᵒᵖ (ModuleCat.{u + 1} Λ)).obj Y ≅
      (Functor.whiskeringLeft _ _ (ModuleCat.{u + 1} Λ)).obj
        (CostructuredArrow.proj (etaleToProEt X).op Y) ⋙ colim :=
  NatIso.ofComponents (fun F =>
    (etaleToProEt X).op.leftKanExtensionObjIsoColimit F Y) (fun {F₁ F₂} φ => by
    apply (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit
      (etaleToProEt X).op F₁ Y).hom_ext
    intro T
    have h₂ := congr_app ((etaleToProEt X).op.lanUnit.naturality φ) T.left
    change φ.app T.left ≫ ((etaleToProEt X).op.leftKanExtensionUnit F₂).app T.left =
      ((etaleToProEt X).op.leftKanExtensionUnit F₁).app T.left ≫
        ((etaleToProEt X).op.lan.map φ).app ((etaleToProEt X).op.obj T.left) at h₂
    change
      (((etaleToProEt X).op.leftKanExtensionUnit F₁).app T.left ≫
        ((etaleToProEt X).op.leftKanExtension F₁).map T.hom) ≫
          (((etaleToProEt X).op.lan.map φ).app Y ≫
            ((etaleToProEt X).op.leftKanExtensionObjIsoColimit F₂ Y).hom) =
      (((etaleToProEt X).op.leftKanExtensionUnit F₁).app T.left ≫
        ((etaleToProEt X).op.leftKanExtension F₁).map T.hom) ≫
          (((etaleToProEt X).op.leftKanExtensionObjIsoColimit F₁ Y).hom ≫
            colim.map (Functor.whiskerLeft (CostructuredArrow.proj _ Y) φ))
    simp only [Category.assoc, NatTrans.naturality_assoc,
      ← reassoc_of% h₂, Functor.ι_leftKanExtensionObjIsoColimit_hom_assoc]
    change φ.app T.left ≫
        ((etaleToProEt X).op.leftKanExtensionUnit F₂).app T.left ≫
        ((etaleToProEt X).op.leftKanExtension F₂).map T.hom ≫
        ((etaleToProEt X).op.leftKanExtensionObjIsoColimit F₂ Y).hom =
      colimit.ι _ T ≫ colimMap (Functor.whiskerLeft (CostructuredArrow.proj _ Y) φ)
    rw [Functor.ι_leftKanExtensionObjIsoColimit_hom, ι_colimMap]
    rfl)

variable [∀ F : X.Etaleᵒᵖ ⥤ ModuleCat.{u + 1} Λ,
    (etaleToProEt X).op.HasLeftKanExtension F]

variable [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))]
variable [HasDerivedCategory (Sheaf (ProEt.topology X) (ModuleCat.{u + 1} Λ))]

end AlgebraicGeometry.Scheme

end

end
