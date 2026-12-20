/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Homology.Augment
public import ReasLib.AlgebraicGeometry.Scheme.Module.Biproduct
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cech.Resolution
public import ReasLib.AlgebraicTopology.Cech.OrderedIndex

/-!
# Ordered module-valued Čech complexes

This module constructs the bounded ordered Čech complex of a module sheaf for a finite linearly
ordered family of opens of a scheme, together with its canonical augmentation.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped BigOperators

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ModuleCech.Ordered

variable {X : Scheme.{u}} {ι : Type u} [Finite ι] [LinearOrder ι]

/-- The pushed-forward restriction belonging to a strictly increasing Čech index. -/
abbrev summand (𝒰 : ι → X.Opens) (ℱ : X.Modules) (p : ℕ)
    (σ : OrderedCechIndex ι p) : X.Modules :=
  AlgebraicGeometry.Scheme.openCoverModuleCechSummand 𝒰 ℱ p σ.toFun

/-- The finite biproduct of the summands indexed by strictly increasing tuples of length
`p + 1`. -/
abbrev term (𝒰 : ι → X.Opens) (ℱ : X.Modules) (p : ℕ) : X.Modules :=
  ⨁ (fun σ : OrderedCechIndex ι p ↦ summand 𝒰 ℱ p σ)

/-- Deleting one entry from an ordered index induces the corresponding restriction morphism. -/
abbrev restriction (𝒰 : ι → X.Opens) (ℱ : X.Modules) {p : ℕ}
    (σ : OrderedCechIndex ι (p + 1)) (j : Fin (p + 2)) :
    summand 𝒰 ℱ p (σ.delete j) ⟶ summand 𝒰 ℱ (p + 1) σ :=
  AlgebraicGeometry.Scheme.openCoverModuleCechRestriction 𝒰 ℱ σ.toFun j

/-- The alternating restriction differential between consecutive ordered Čech terms. -/
noncomputable def differential (𝒰 : ι → X.Opens) (ℱ : X.Modules) (p : ℕ) :
    term 𝒰 ℱ p ⟶ term 𝒰 ℱ (p + 1) :=
  biproduct.lift fun σ : OrderedCechIndex ι (p + 1) ↦
    ∑ j : Fin (p + 2),
      (-1 : ℤ) ^ (j : ℕ) •
        (biproduct.π (fun τ : OrderedCechIndex ι p ↦ summand 𝒰 ℱ p τ) (σ.delete j) ≫
          restriction 𝒰 ℱ σ j)

/-- A target projection of the ordered differential is the signed sum of the restriction
components. -/
theorem differential_π (𝒰 : ι → X.Opens) (ℱ : X.Modules) (p : ℕ)
    (σ : OrderedCechIndex ι (p + 1)) :
    differential 𝒰 ℱ p ≫
        biproduct.π (fun τ : OrderedCechIndex ι (p + 1) ↦ summand 𝒰 ℱ (p + 1) τ) σ =
      ∑ j : Fin (p + 2),
        (-1 : ℤ) ^ (j : ℕ) •
          (biproduct.π (fun τ : OrderedCechIndex ι p ↦ summand 𝒰 ℱ p τ) (σ.delete j) ≫
            restriction 𝒰 ℱ σ j) := by
  exact biproduct.lift_π _ _

/-- The canonical map from a module sheaf to the degree-zero ordered Čech term. -/
noncomputable def augmentationMap (𝒰 : ι → X.Opens) (ℱ : X.Modules) :
    ℱ ⟶ term 𝒰 ℱ 0 :=
  biproduct.lift fun σ : OrderedCechIndex ι 0 ↦
    (RingedSpace.OpenSubspace.Pushforward.adjunction X.toRingedSpace
      (TopCat.Presheaf.Cech.intersection 𝒰 σ.toFun)).unit.app ℱ

/-- Each projection of the augmentation map is the unit for restriction to the corresponding
open and pushforward. -/
theorem augmentationMap_π (𝒰 : ι → X.Opens) (ℱ : X.Modules)
    (σ : OrderedCechIndex ι 0) :
    augmentationMap 𝒰 ℱ ≫
        biproduct.π (fun τ : OrderedCechIndex ι 0 ↦ summand 𝒰 ℱ 0 τ) σ =
      (RingedSpace.OpenSubspace.Pushforward.adjunction X.toRingedSpace
        (TopCat.Presheaf.Cech.intersection 𝒰 σ.toFun)).unit.app ℱ := by
  exact biproduct.lift_π _ _

end AlgebraicGeometry.Scheme.ModuleCech.Ordered

end
