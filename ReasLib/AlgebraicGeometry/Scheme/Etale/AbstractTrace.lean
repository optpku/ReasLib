/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Algebra.Category.ProfiniteGrp.AbstractTrace
public import ReasLib.AlgebraicGeometry.Scheme.FundamentalGroup.FiniteFieldDegree
public import ReasLib.AlgebraicGeometry.Scheme.Etale.KPi1
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.AssociatedSheaf
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.Basic

/-! # Étale cohomology and abstract trace formulas over finite fields -/

@[expose] public section
open AlgebraicGeometry AlgebraicGeometry.Scheme CategoryTheory CategoryTheory.Limits
open CategoryTheory.Action.ModuleCat ProfiniteGrp ProfiniteGrp.ContinuousTrace
open scoped Ring
noncomputable section
universe u

namespace AlgebraicGeometry.SchemeOverField
variable {k : Type u} [Field k] [Fintype k] (X : SchemeOverField k)
variable [ConnectedSpace X.left] [ConnectedSpace (geometricBaseChange X)]
variable [ConnectedSpace (Spec (CommRingCat.of k))]
variable [CompactSpace X.left] [QuasiSeparatedSpace X.left]
variable (η : GeometricPoint (geometricBaseChange X))

namespace EtaleTrace
variable {Λ : Type (u + 1)} [Ring Λ] [Finite Λ]
variable [∀ Y : Scheme.{u}, HasWeakSheafify Y.smallEtaleTopology (ModuleCat.{u + 1} Λ)]
variable [∀ {Y Z : Scheme.{u}} (f : Y ⟶ Z) (F : Z.Etaleᵒᵖ ⥤ ModuleCat.{u + 1} Λ),
  (smallEtalePullback f).op.HasLeftKanExtension F]
variable [∀ U : X.left.Etale,
  HasWeakSheafify (X.left.smallEtaleTopology.over U) (ModuleCat.{u + 1} Λ)]
variable [EnoughInjectives (Sheaf X.left.smallEtaleTopology (ModuleCat.{u + 1} Λ))]

end EtaleTrace

end AlgebraicGeometry.SchemeOverField
