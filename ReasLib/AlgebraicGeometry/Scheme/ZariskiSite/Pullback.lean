/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.MorphismProperty.OverAdjunction
public import ReasLib.AlgebraicGeometry.Scheme.ZariskiSite.Basic
public import ReasLib.CategoryTheory.Sites.MorphismOfSites

/-!
# Pullback on small Zariski sites

The small Zariski site is a full subcategory of an over-category on open
immersions. Its base-change functor is the generic morphism-property pullback
functor supplied by Mathlib.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open Opposite
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

variable {S T : Scheme.{u}}

/-- Base change along `f` on the small Zariski sites of schemes. -/
noncomputable abbrev smallZariskiPullback (f : T ⟶ S) :
    S.smallZariskiSite ⥤ T.smallZariskiSite :=
  MorphismProperty.Over.pullback @IsOpenImmersion ⊤ f

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Evaluation of a chosen left Kan extension along small-Zariski base change is the
corresponding costructured-arrow colimit. -/
private noncomputable def smallZariskiLanEvaluationIsoColim
    (f : T ⟶ S) (X : T.smallZariskiSiteᵒᵖ) :
    (smallZariskiPullback f).op.lan ⋙
        (CategoryTheory.evaluation T.smallZariskiSiteᵒᵖ (Type (u + 1))).obj X ≅
      (Functor.whiskeringLeft _ _ (Type (u + 1))).obj
          (CostructuredArrow.proj (smallZariskiPullback f).op X) ⋙ colim :=
  NatIso.ofComponents (fun G =>
    IsColimit.coconePointUniqueUpToIso
      (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit
        (smallZariskiPullback f).op G X)
      (colimit.isColimit _)) (fun {G₁ G₂} φ => by
        apply (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit
          (smallZariskiPullback f).op G₁ X).hom_ext
        intro Y
        have h₁ := fun (G : S.smallZariskiSiteᵒᵖ ⥤ Type (u + 1)) =>
          IsColimit.comp_coconePointUniqueUpToIso_hom
            (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit
              (smallZariskiPullback f).op G X)
            (colimit.isColimit _) Y
        have h₂ := congr_app
          ((smallZariskiPullback f).op.lanUnit.naturality φ) Y.left
        dsimp at h₁ h₂ ⊢
        simp only [Category.assoc] at h₁ ⊢
        simp only [Functor.lan, Functor.lanUnit] at h₂ ⊢
        rw [reassoc_of% h₁, NatTrans.naturality_assoc, ← reassoc_of% h₂, h₁,
          ι_colimMap, Functor.whiskerLeft_app]
        rfl)

end AlgebraicGeometry.Scheme
