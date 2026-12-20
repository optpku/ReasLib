/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.SiteExtComparison
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Stalk
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Point.FiniteLinearLift
public import ReasLib.CategoryTheory.Sites.Point.OverFiber
public import ReasLib.CategoryTheory.Sites.LocallyConstant.PointedChart
public import Mathlib.CategoryTheory.Sites.CoverLifting

/-!
# Constant module charts at geometric stalks

Restricting a constant module sheaf along a map of étale neighborhoods
preserves its constant model. Given an identification of a sheaf with a
constant module sheaf on a pointed étale neighborhood, the model module maps
to the geometric stalk by taking constant sections and then their germs.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.GeometricPoint
noncomputable section
universe u

namespace ActualLinearHomStalk
variable {Y : Scheme.{u}}
variable (R : Type (u + 1)) [CommRing R] (xbar : GeometricPoint Y)
variable (F G : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} R))

variable [HasWeakSheafify Y.smallEtaleTopology (ModuleCat.{u + 1} R)]
variable [∀ U : Y.Etale, HasWeakSheafify (Y.smallEtaleTopology.over U) (ModuleCat.{u + 1} R)]

/-- Restricting a constant module sheaf along a map of neighborhoods keeps its constant model.
Both directions come from the native sheafification/continuous-pushforward comparison. -/
def constantRestrictionIso {U W : Y.Etale} (f : W ⟶ U) (M : ModuleCat.{u + 1} R) :
    (Y.smallEtaleTopology.overMapPullback (ModuleCat.{u + 1} R) f).obj
        ((constantSheaf (Y.smallEtaleTopology.over U) (ModuleCat.{u + 1} R)).obj M) ≅
      (constantSheaf (Y.smallEtaleTopology.over W) (ModuleCat.{u + 1} R)).obj M :=
  ((Over.map f).pushforwardContinuousSheafificationCompatibility (ModuleCat.{u + 1} R)
    (Y.smallEtaleTopology.over W) (Y.smallEtaleTopology.over U)).symm.app
      ((Functor.const (Over U)ᵒᵖ).obj M)

/-- The model of a given constant chart maps to the ambient stalk by its constant sections. -/
def modelToStalk (U : Y.Etale) (p : xbar.toSmallEtalePoint.fiber.obj U)
    (M : ModuleCat.{u + 1} R)
    (e : F.over U ≅ (constantSheaf (Y.smallEtaleTopology.over U) (ModuleCat.{u + 1} R)).obj M) :
    M ⟶ (xbar.toSmallEtalePoint.sheafFiber (A := ModuleCat.{u + 1} R)).obj F :=
  (toSheafify (Y.smallEtaleTopology.over U)
      ((Functor.const (Over U)ᵒᵖ).obj M)).app (op (Over.mk (𝟙 U))) ≫
    e.inv.hom.app (op (Over.mk (𝟙 U))) ≫ xbar.toSmallEtalePoint.toPresheafFiber U p F.obj

variable [ConnectedSpace Y]
variable [hR : Finite R] [hF : Sheaf.IsFiniteTypeLocallyConstantModule F]

end ActualLinearHomStalk
