/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.Topology.Constructible
public import ReasLib.AlgebraicGeometry.Scheme.LocallyClosedReduction
public import ReasLib.CategoryTheory.Sites.LocallyConstant.Finite
public import ReasLib.Topology.Stratification.Partition
public import ReasLib.AlgebraicGeometry.Scheme.ProEtale.ModulePullback

/-!
# Constructible sheaves of modules on the small pro-étale site

A sheaf of `Λ`-modules on `X_proétale` is constructible when every affine open admits a
finite constructible locally closed decomposition on which the restriction is locally
constant of finite type.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace Topology

noncomputable section

universe u w

namespace AlgebraicGeometry.Scheme.ProEt

variable {X : Scheme.{u}} {Λ : Type w} [CommRing Λ] [IsNoetherianRing Λ]
variable [HasWeakSheafify (topology X) (ModuleCat.{w} Λ)]
variable [∀ U : X.ProEt, HasWeakSheafify ((topology X).over U) (ModuleCat.{w} Λ)]
variable [∀ {Y : Scheme.{u}} (f : Y ⟶ X) (P : X.ProEtᵒᵖ ⥤ ModuleCat.{w} Λ),
  (baseChange f).op.HasLeftKanExtension P]
variable [∀ {Y : Scheme.{u}}, HasWeakSheafify (topology Y) (ModuleCat.{w} Λ)]
variable [∀ {Y : Scheme.{u}} (U : Y.ProEt),
  HasWeakSheafify ((topology Y).over U) (ModuleCat.{w} Λ)]

end AlgebraicGeometry.Scheme.ProEt
