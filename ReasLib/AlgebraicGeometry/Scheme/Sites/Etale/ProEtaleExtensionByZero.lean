/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.ProEtaleComparison
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.ExtensionByZero
public import ReasLib.AlgebraicGeometry.Scheme.ProEtale.ExtensionByZero

/-!
# Étale and pro-étale sites for extension by zero

This module re-exports the inclusion of the small étale site into the small
pro-étale site, along with the restriction and sheaf constructions used
for extension by zero on both sites.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

noncomputable section

universe u w

namespace AlgebraicGeometry.Scheme

variable {U X : Scheme.{u}} (j : U ⟶ X) [Etale j]

section

variable [∀ F : U.Etaleᵒᵖ ⥤ AddCommGrpCat.{w},
  (etaleRestriction j).op.HasLeftKanExtension F]
variable [HasWeakSheafify X.smallEtaleTopology AddCommGrpCat.{w}]
variable [∀ F : U.ProEtᵒᵖ ⥤ AddCommGrpCat.{w},
  (ProEt.restriction j).op.HasLeftKanExtension F]
variable [HasWeakSheafify (ProEt.topology X) AddCommGrpCat.{w}]
variable [∀ F : U.Etaleᵒᵖ ⥤ AddCommGrpCat.{w},
  (etaleToProEt U).op.HasLeftKanExtension F]
variable [HasWeakSheafify (ProEt.topology U) AddCommGrpCat.{w}]
variable [∀ F : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{w},
  (etaleToProEt X).op.HasLeftKanExtension F]

end

end AlgebraicGeometry.Scheme
