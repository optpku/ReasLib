/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.FiniteLocallyConstant.StalkComparison
public import ReasLib.CategoryTheory.Action.ModuleCat.OpenStabilizer.DerivedInvariants
public import ReasLib.CategoryTheory.Homology.CohomologicalDeltaFunctor.Effaceable
public import ReasLib.CategoryTheory.Sites.Point.MorphismOfSites
public import Mathlib.CategoryTheory.Sites.Point.Category
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.LocallyConstantPullback

/-!
# Base-change adjunction for ambient étale sheaves

For a morphism of connected schemes and finite ring coefficients, this module
records the adjoint functor instances for base change on the small étale
sites. Sheaf pullback is left adjoint to continuous direct image, so pullback
preserves the colimits used to realize sheaves from representations.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Action.ModuleCat Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.GeometricPoint
noncomputable section
universe u

namespace AlgebraicGeometry.Scheme.AmbientAssociatedSheaf
variable {X Y : Scheme.{u}} [ConnectedSpace X] [ConnectedSpace Y]
variable (Λ : Type (u + 1)) [Ring Λ] [Finite Λ]
variable (f : X ⟶ Y) (xbar : GeometricPoint X)

variable [HasWeakSheafify X.smallEtaleTopology (ModuleCat.{u + 1} Λ)]
variable [HasWeakSheafify Y.smallEtaleTopology (ModuleCat.{u + 1} Λ)]
variable [∀ P : Y.Etaleᵒᵖ ⥤ ModuleCat.{u + 1} Λ,
    (smallEtalePullback f).op.HasLeftKanExtension P]

/-- The specified sheaf pullback is left adjoint to continuous direct image. -/
instance baseChangePushforward_isRightAdjoint :
    ((smallEtalePullback f).sheafPushforwardContinuous (ModuleCat.{u + 1} Λ)
      Y.smallEtaleTopology X.smallEtaleTopology).IsRightAdjoint :=
  (smallEtalePullback_sheafAdjunction f (ModuleCat.{u + 1} Λ)).isRightAdjoint

variable [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{u + 1} Λ)]
variable [∀ U : Y.Etale, HasWeakSheafify (Y.smallEtaleTopology.over U) (ModuleCat.{u + 1} Λ)]

/-- Pullback preserves the realization colimit through its existing geometric adjunction. -/
instance baseChangePullback_isLeftAdjoint :
    ((smallEtalePullback f).sheafPullback (ModuleCat.{u + 1} Λ)
      Y.smallEtaleTopology X.smallEtaleTopology).IsLeftAdjoint :=
  (smallEtalePullback_sheafAdjunction f (ModuleCat.{u + 1} Λ)).isLeftAdjoint

end AlgebraicGeometry.Scheme.AmbientAssociatedSheaf
