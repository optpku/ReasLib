/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Constructible.Support
public import Mathlib.CategoryTheory.ObjectProperty.Ind
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Torsion
public import Mathlib.Topology.Sets.Closeds

/-!
# Constructible étale sheaves with support away from a point

For a specified point, this module defines the object property of being constructible
with support contained in a closed subset that omits the point. It gives versions
for abelian sheaves and for sheaves of modules over a Noetherian ring. It also
re-exports the categorical setup for filtered colimits of constructible sheaves.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.ObjectProperty
open AlgebraicGeometry
open TopologicalSpace

universe u

namespace CategoryTheory.Sheaf

variable {X : Scheme.{u}} [IsNoetherian X]

variable {X : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X]

/-- Constructible étale abelian sheaves whose support is contained in a closed subset avoiding a
specified point `η`. -/
def IsConstructibleEtaleAddCommGrp.SupportAway
    (η : X) :
    ObjectProperty (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) :=
  fun G ↦ IsConstructibleEtaleAddCommGrp
      (fun {Y} f ↦
        ((Scheme.smallEtalePullback f).sheafPullback (AddCommGrpCat.{u + 1})
          X.smallEtaleTopology Y.smallEtaleTopology).obj)
      (fun {Y} G ↦ IsFiniteLocallyConstantAddCommGrp G) G ∧
    ∃ Z : Closeds X, η ∉ Z ∧ abelianSheafSupport G ⊆ (Z : Set X)

/-- Constructible étale module sheaves whose support is contained in a closed subset avoiding a
specified point `η`. -/
def IsConstructibleEtaleModule.SupportAway
    {Λ : Type (u + 1)} [Ring Λ] [IsNoetherianRing Λ]
    (η : X) :
    ObjectProperty (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)) :=
  fun G ↦ IsConstructibleEtaleModule
      (fun {Y} f ↦
        ((Scheme.smallEtalePullback f).sheafPullback (ModuleCat.{u + 1} Λ)
          X.smallEtaleTopology Y.smallEtaleTopology).obj)
      (fun {Y} G ↦ IsFiniteTypeLocallyConstantModule G) G ∧
    ∃ Z : Closeds X, η ∉ Z ∧ moduleSheafSupport G ⊆ (Z : Set X)

end CategoryTheory.Sheaf
