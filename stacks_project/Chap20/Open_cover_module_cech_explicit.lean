/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Lattice
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.Pushforward.Comparison
public import stacks_project.Chap20.Lemma_20_9_3
public import ReasLib.Topology.Opens.Instances

@[expose] public section

open CategoryTheory Opposite
open CategoryTheory.Limits
open TopologicalSpace
open AlgebraicGeometry
open scoped RingedSpace.Hom
open scoped BigOperators

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace

variable {X : RingedSpace.{u}} {ι : Type u}

local notation "ModX" => RingedSpace.Modules X

/-- The tuple-indexed pushed-forward restriction whose product over all `(p + 1)`-tuples is the
degree-`p` term `openCoverModuleCechTerm 𝒰 ℱ p`. This is the canonical summand family underlying
the module-valued Čech term owner. -/
noncomputable abbrev openCoverModuleCechSummand
    (𝒰 : ι → Opens X.carrier) (ℱ : ModX) (p : ℕ) :
    (Fin (p + 1) → ι) → ModX :=
  fun σ ↦
    (modulePushforwardFromOpen (cechIntersection 𝒰 σ)).obj
      ((moduleRestrictionToOpen X (cechIntersection 𝒰 σ)).obj ℱ)

/-- The degree-`p` term expected in the module-valued Čech resolution of `ℱ` for the open cover
`𝒰`. It is the product over all `(p + 1)`-tuples `σ` of the pushed-forward restriction
`(j_σ)_*(ℱ|_{U_{i₀} ∩ ⋯ ∩ U_{iₚ}})`. -/
noncomputable abbrev openCoverModuleCechTerm
    (𝒰 : ι → Opens X.carrier) (ℱ : ModX) (p : ℕ)
    [HasProduct (openCoverModuleCechSummand 𝒰 ℱ p)] :
    ModX :=
  ∏ᶜ fun σ : Fin (p + 1) → ι ↦
    openCoverModuleCechSummand 𝒰 ℱ p σ

/-- Omitting one entry of a Čech tuple induces the corresponding restriction map between the
associated pushed-forward module summands. -/
noncomputable abbrev openCoverModuleCechRestriction
    (𝒰 : ι → Opens X.carrier) (ℱ : ModX) {p : ℕ}
    (σ : Fin (p + 2) → ι) (j : Fin (p + 2)) :
    openCoverModuleCechSummand 𝒰 ℱ p (σ ∘ j.succAboveEmb) ⟶
      openCoverModuleCechSummand 𝒰 ℱ (p + 1) σ :=
  OpenSubspace.Pushforward.restrictionMap (cechIntersection_le_succAbove 𝒰 σ j) ℱ

/-- The degree-`p` differential in the module-valued Čech complex of `ℱ` for the open cover
`𝒰`. -/
noncomputable def openCoverModuleCechDifferential
    (𝒰 : ι → Opens X.carrier) (ℱ : ModX) (p : ℕ)
    [HasProduct (openCoverModuleCechSummand 𝒰 ℱ p)]
    [HasProduct (openCoverModuleCechSummand 𝒰 ℱ (p + 1))] :
    openCoverModuleCechTerm 𝒰 ℱ p ⟶ openCoverModuleCechTerm 𝒰 ℱ (p + 1) :=
  Pi.lift fun σ : Fin (p + 2) → ι ↦
    ∑ j : Fin (p + 2),
      (-1 : ℤ) ^ (j : ℕ) •
        (Pi.π
            (openCoverModuleCechSummand 𝒰 ℱ p)
            (σ ∘ j.succAboveEmb) ≫
          openCoverModuleCechRestriction 𝒰 ℱ σ j)

/-- The degree-zero Čech augmentation map from `ℱ` to the product of the pushed-forward
restrictions on the members of the open cover `𝒰`. -/
noncomputable def openCoverModuleCechAugmentationMap
    (𝒰 : ι → Opens X.carrier) (ℱ : ModX)
    [HasProduct (openCoverModuleCechSummand 𝒰 ℱ 0)] :
    ℱ ⟶ openCoverModuleCechTerm 𝒰 ℱ 0 :=
  Pi.lift fun σ : Fin 1 → ι ↦
    (OpenSubspace.Pushforward.adjunction X (cechIntersection 𝒰 σ)).unit.app ℱ

section

variable [HasProducts ModX]

end

end AlgebraicGeometry.RingedSpace
