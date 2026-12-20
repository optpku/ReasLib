/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Restriction
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Module.Sheafification
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale

/-!
# Abelian extension by zero on the étale site

For an étale morphism `j : U ⟶ X`, the extension-by-zero construction uses left Kan
extension of presheaves of abelian groups from the affine étale site of `U` to the étale
site of `X`. This module supplies the pointwise colimits for that Kan extension by
showing that the indexing comma categories are essentially small.
-/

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
