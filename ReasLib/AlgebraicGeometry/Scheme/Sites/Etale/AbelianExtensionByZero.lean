/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.ExtensionByZero
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

variable {U X : Scheme.{u}}

/-- The comma categories of affine étale restriction admit colimits of abelian groups. -/
instance affineRestriction_hasColimitsOfShape (j : U ⟶ X) [Etale j] (Y : X.Etaleᵒᵖ) :
    HasColimitsOfShape
      (CostructuredArrow (AffineEtale.Spec U ⋙ etaleRestriction j).op Y)
      AddCommGrpCat.{u} :=
  hasColimitsOfShape_of_essentiallySmall.{u} _ _

/-- The affine étale presentation supplies left Kan extensions along étale restriction. -/
instance affineRestriction_op_hasLeftKanExtension (j : U ⟶ X) [Etale j]
    (F : U.AffineEtaleᵒᵖ ⥤ AddCommGrpCat.{u}) :
    (AffineEtale.Spec U ⋙ etaleRestriction j).op.HasLeftKanExtension F :=
  (Functor.pointwiseLeftKanExtensionIsPointwiseLeftKanExtension
    (AffineEtale.Spec U ⋙ etaleRestriction j).op F).hasLeftKanExtension

end AlgebraicGeometry.Scheme.Etale
