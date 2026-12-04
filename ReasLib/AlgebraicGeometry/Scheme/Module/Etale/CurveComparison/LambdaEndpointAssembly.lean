/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.ArithmeticGeometricTrace
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.GeometricCompactSupportBaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.CurveCompactificationRefinement
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.FiniteHigherEquivariance
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.ResidualSitePairing

/-!
# Compactly supported comparisons for finite commutative coefficients

This module re-exports the arithmetic and geometric trace comparison,
geometric base change for compact supports, and refinements of curve
compactifications. It also collects the finite-coefficient higher comparison
and the residual site pairing used with those constructions.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Action.ModuleCat
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.SchemeOverField
open AlgebraicGeometry.Scheme.GeometricPoint
noncomputable section
universe u

namespace ActualLambdaEndpoint
section ForgetExtension
variable (Λ : Type (u + 1)) [CommRing Λ]
variable {U Y : Scheme.{u}} (j : U ⟶ Y) [IsOpenImmersion j]
variable [HasWeakSheafify U.smallEtaleTopology (ModuleCat.{u + 1} Λ)]
variable [HasWeakSheafify Y.smallEtaleTopology (ModuleCat.{u + 1} Λ)]
variable [HasSheafify U.smallEtaleTopology AddCommGrpCat.{u + 1}]
variable [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u + 1}]
variable [U.smallEtaleTopology.HasSheafCompose (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1})]
variable [Y.smallEtaleTopology.HasSheafCompose (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1})]
variable [∀ F : U.Etaleᵒᵖ ⥤ ModuleCat.{u + 1} Λ, (etaleRestriction j).op.HasLeftKanExtension F]
variable [∀ F : U.Etaleᵒᵖ ⥤ AddCommGrpCat.{u + 1}, (etaleRestriction j).op.HasLeftKanExtension F]

end ForgetExtension

section ScalarAssociated
variable (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ]
variable {Y : Scheme.{u}} [ConnectedSpace Y] (xbar : GeometricPoint Y)

variable [HasWeakSheafify Y.smallEtaleTopology (ModuleCat.{u + 1} Λ)]
variable [∀ U : Y.Etale, HasWeakSheafify (Y.smallEtaleTopology.over U) (ModuleCat.{u + 1} Λ)]
variable [HasWeakSheafify Y.smallEtaleTopology (ModuleCat.{u + 1} (ActualRootsModule.Coeff.{u} (Nat.card Λ)))]
variable [∀ U : Y.Etale, HasWeakSheafify (Y.smallEtaleTopology.over U)
    (ModuleCat.{u + 1} (ActualRootsModule.Coeff.{u} (Nat.card Λ)))]

end ScalarAssociated
end ActualLambdaEndpoint
