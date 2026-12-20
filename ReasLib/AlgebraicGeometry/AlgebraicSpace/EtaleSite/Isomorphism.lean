/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.PresentationRestriction
public import Mathlib.CategoryTheory.Sites.GlobalSections

/-! # Restriction along étale isomorphisms

Restriction along an étale isomorphism cancels restriction along its inverse and preserves
global sections of abelian sheaves.
-/

-- Local declaration justification (metaprogramming implementation): exposed concrete maps
-- use private Prop-valued compatibility and naturality laws.
set_option backward.privateInPublic true

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits CategoryTheory.Functor
open Opposite

noncomputable section
universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}}

set_option backward.isDefEq.respectTransparency false in
/-- The inverse of an étale isomorphism of algebraic spaces is étale. -/
instance instEtale_inv_of_isIso {X Y : AlgebraicSpace S} (φ : X ⟶ Y)
    [IsIso φ] [Etale φ] : Etale (inv φ) := by
  letI : IsIso (C := (Over S)ᵒᵖ ⥤ Type u)
      (CategoryTheory.inv (C := AlgebraicSpace S) φ) :=
    ⟨⟨φ, IsIso.inv_hom_id (C := AlgebraicSpace S) φ,
      IsIso.hom_inv_id (C := AlgebraicSpace S) φ⟩⟩
  refine ⟨fun ψ hψ => ?_⟩
  show (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf
    (ψ ≫ CategoryTheory.inv (C := AlgebraicSpace S) φ)
  exact (MorphismProperty.cancel_right_of_respectsIso (C := (Over S)ᵒᵖ ⥤ Type u)
    (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf ψ
      (CategoryTheory.inv (C := AlgebraicSpace S) φ)).mpr hψ

set_option backward.isDefEq.respectTransparency false in
/-- The identity chart maps respect the structure maps after cancelling inverse restriction. -/
private lemma etaleRestriction_comp_inv_w {X Y : AlgebraicSpace S} (φ : X ⟶ Y) [IsIso φ] [Etale φ] (U : smallEtaleSite X) :
    (ofOverFunctor S).map (𝟙 U.left) ≫ U.hom = ((etaleRestriction φ ⋙ etaleRestriction (inv φ)).obj U).hom ≫ 𝟙 X :=
  by
    change (ofOverFunctor S).map (𝟙 U.left) ≫ U.hom =
      ((U.hom ≫ φ) ≫ CategoryTheory.inv (C := AlgebraicSpace S) φ) ≫ 𝟙 X
    simp only [(ofOverFunctor S).map_id, Category.id_comp,
      Category.comp_id, Category.assoc,
      IsIso.hom_inv_id (C := AlgebraicSpace S) φ]
    exact (Category.comp_id (obj := AlgebraicSpace S) U.hom).symm

/-- The identity chart maps identify double restriction with the original chart. -/
private def etaleRestriction_comp_invComponent {X Y : AlgebraicSpace S} (φ : X ⟶ Y) [IsIso φ] [Etale φ] (U : smallEtaleSite X) :
    (etaleRestriction φ ⋙ etaleRestriction (inv φ)).obj U ≅ U :=
  MorphismProperty.Comma.isoMk (X := (etaleRestriction φ ⋙ etaleRestriction (inv φ)).obj U) (Y := U) (Iso.refl U.left) (Iso.refl U.right) (etaleRestriction_comp_inv_w φ U)

/-- The cancellation maps commute with morphisms of charts. -/
private lemma etaleRestriction_comp_inv_naturality {X Y : AlgebraicSpace S} (φ : X ⟶ Y) [IsIso φ] [Etale φ]
    {U V : smallEtaleSite X} (k : U ⟶ V) :
    (etaleRestriction φ ⋙ etaleRestriction (inv φ)).map k ≫ (etaleRestriction_comp_invComponent φ V).hom =
      (etaleRestriction_comp_invComponent φ U).hom ≫ (𝟭 (smallEtaleSite X)).map k :=
  by
    apply MorphismProperty.CostructuredArrow.Hom.ext
    change k.left ≫ 𝟙 V.left = 𝟙 U.left ≫ k.left
    simp only [Category.comp_id, Category.id_comp]

/-- Restriction along an étale isomorphism and its inverse cancels on the source site. -/
def etaleRestriction_comp_inv {X Y : AlgebraicSpace S} (φ : X ⟶ Y) [IsIso φ] [Etale φ] :
    etaleRestriction φ ⋙ etaleRestriction (inv φ) ≅ 𝟭 (smallEtaleSite X) :=
  NatIso.ofComponents (etaleRestriction_comp_invComponent φ) (fun k => etaleRestriction_comp_inv_naturality φ k)

set_option backward.isDefEq.respectTransparency false in
/-- The identity chart maps respect the structure maps after cancelling inverse restriction. -/
private lemma etaleRestriction_inv_comp_w {X Y : AlgebraicSpace S} (φ : X ⟶ Y) [IsIso φ] [Etale φ] (U : smallEtaleSite Y) :
    (ofOverFunctor S).map (𝟙 U.left) ≫ U.hom = ((etaleRestriction (inv φ) ⋙ etaleRestriction φ).obj U).hom ≫ 𝟙 Y :=
  by
    change (ofOverFunctor S).map (𝟙 U.left) ≫ U.hom =
      ((U.hom ≫ CategoryTheory.inv (C := AlgebraicSpace S) φ) ≫ φ) ≫ 𝟙 Y
    simp only [(ofOverFunctor S).map_id, Category.id_comp,
      Category.comp_id, Category.assoc,
      IsIso.inv_hom_id (C := AlgebraicSpace S) φ]
    exact (Category.comp_id (obj := AlgebraicSpace S) U.hom).symm

/-- The identity chart maps identify double restriction with the original chart. -/
private def etaleRestriction_inv_compComponent {X Y : AlgebraicSpace S} (φ : X ⟶ Y) [IsIso φ] [Etale φ] (U : smallEtaleSite Y) :
    (etaleRestriction (inv φ) ⋙ etaleRestriction φ).obj U ≅ U :=
  MorphismProperty.Comma.isoMk (X := (etaleRestriction (inv φ) ⋙ etaleRestriction φ).obj U) (Y := U) (Iso.refl U.left) (Iso.refl U.right) (etaleRestriction_inv_comp_w φ U)

/-- The cancellation maps commute with morphisms of charts. -/
private lemma etaleRestriction_inv_comp_naturality {X Y : AlgebraicSpace S} (φ : X ⟶ Y) [IsIso φ] [Etale φ]
    {U V : smallEtaleSite Y} (k : U ⟶ V) :
    (etaleRestriction (inv φ) ⋙ etaleRestriction φ).map k ≫ (etaleRestriction_inv_compComponent φ V).hom =
      (etaleRestriction_inv_compComponent φ U).hom ≫ (𝟭 (smallEtaleSite Y)).map k :=
  by
    apply MorphismProperty.CostructuredArrow.Hom.ext
    change k.left ≫ 𝟙 V.left = 𝟙 U.left ≫ k.left
    simp only [Category.comp_id, Category.id_comp]

/-- Restriction along an étale isomorphism and its inverse cancels on the target site. -/
def etaleRestriction_inv_comp {X Y : AlgebraicSpace S} (φ : X ⟶ Y) [IsIso φ] [Etale φ] :
    etaleRestriction (inv φ) ⋙ etaleRestriction φ ≅ 𝟭 (smallEtaleSite Y) :=
  NatIso.ofComponents (etaleRestriction_inv_compComponent φ) (fun k => etaleRestriction_inv_comp_naturality φ k)

end AlgebraicGeometry.AlgebraicSpace
