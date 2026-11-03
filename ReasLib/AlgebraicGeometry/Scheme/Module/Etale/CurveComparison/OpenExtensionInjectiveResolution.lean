/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.NoncommGeometricSource
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.RootsModuleSheaf

@[expose] public section
open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme
noncomputable section
universe u

namespace OpenExtensionInjectiveResolution
variable {X Y : Scheme.{u}} (R : Type (u + 1)) [Ring R]
variable (j : X ⟶ Y) [IsOpenImmersion j]
variable [HasWeakSheafify X.smallEtaleTopology (ModuleCat.{u + 1} R)]
variable [HasWeakSheafify Y.smallEtaleTopology (ModuleCat.{u + 1} R)]
variable [∀ F : X.Etaleᵒᵖ ⥤ ModuleCat.{u + 1} R,
  (etaleRestriction j).op.HasLeftKanExtension F]
variable [EnoughInjectives (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} R))]

variable (F : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} R))

variable [EnoughInjectives (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} R))]

end OpenExtensionInjectiveResolution
