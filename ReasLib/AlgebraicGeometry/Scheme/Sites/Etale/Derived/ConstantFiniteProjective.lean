/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Derived.ConstructibleTorFinite
public import ReasLib.Algebra.Homology.CochainComplex.FiniteProjective
public import ReasLib.CategoryTheory.Sites.LocallyConstant.Derived.ChainMap
public import ReasLib.CategoryTheory.Sites.LocallyConstant.Derived.Model
public import Mathlib.Topology.Connected.Basic

/-!
# Finite projective models on connected étale sites

This module re-exports bounded complexes of finitely generated projective
modules and the machinery for representing derived sheaf objects by cochain
complexes and restricting them to slice sites. It brings these together with
constructibility and finite Tor dimension on the small étale site of a
connected scheme with Noetherian coefficients.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf
open DerivedCategory.TStructure

@[expose] public section

noncomputable section

universe u v

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} [ConnectedSpace X]
variable {Λ : Type v} [CommRing Λ] [IsNoetherianRing Λ]
variable [∀ Y : Scheme.{u}, HasWeakSheafify Y.smallEtaleTopology (ModuleCat.{v} Λ)]
variable [∀ (Y : Scheme.{u}) (U : Y.Etale),
  HasWeakSheafify (Y.smallEtaleTopology.over U) (ModuleCat.{v} Λ)]
variable [∀ (Y Z : Scheme.{u}) (f : Y ⟶ Z) (P : Z.Etaleᵒᵖ ⥤ ModuleCat.{v} Λ),
  (Scheme.smallEtalePullback f).op.HasLeftKanExtension P]
variable [Abelian (Sheaf X.smallEtaleTopology (ModuleCat.{v} Λ))]
variable [∀ U : X.Etale,
  Abelian (Sheaf (X.smallEtaleTopology.over U) (ModuleCat.{v} Λ))]
variable [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{v} Λ))]
variable [∀ U : X.Etale,
  HasDerivedCategory (Sheaf (X.smallEtaleTopology.over U) (ModuleCat.{v} Λ))]
variable [∀ U : X.Etale,
  ((X.smallEtaleTopology.over U).W (A := ModuleCat.{v} Λ)).IsMonoidal]
variable [∀ U : X.Etale,
  (X.smallEtaleTopology.overPullback (ModuleCat.{v} Λ) U).Additive]
variable [∀ U : X.Etale,
  PreservesFiniteLimits (X.smallEtaleTopology.overPullback (ModuleCat.{v} Λ) U)]
variable [∀ U : X.Etale,
  PreservesFiniteColimits (X.smallEtaleTopology.overPullback (ModuleCat.{v} Λ) U)]

end AlgebraicGeometry.Scheme
