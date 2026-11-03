/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.ProEtaleComparison
public import ReasLib.CategoryTheory.Sites.LocallyConstant.FinitePresentation
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction

/-!
# Étale-to-pro-étale comparison of locally constant module sheaves

Canonical inverse image restricts to an equivalence on locally constant sheaves
with finitely presented module models over an arbitrary ring.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open CategoryTheory.Sheaf

noncomputable section

universe u w

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{u}) (Λ : Type w) [Ring Λ]
variable [HasWeakSheafify X.smallEtaleTopology (ModuleCat.{max (u + 1) w} Λ)]
variable [HasWeakSheafify (ProEt.topology X) (ModuleCat.{max (u + 1) w} Λ)]
variable [∀ U : X.Etale,
    HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{max (u + 1) w} Λ)]
variable [∀ U : X.ProEt,
    HasWeakSheafify ((ProEt.topology X).over U) (ModuleCat.{max (u + 1) w} Λ)]
variable [∀ F : X.Etaleᵒᵖ ⥤ ModuleCat.{max (u + 1) w} Λ,
    (etaleToProEt X).op.HasLeftKanExtension F]

end AlgebraicGeometry.Scheme
