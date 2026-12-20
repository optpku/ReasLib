/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Algebra.Homology.HomologicalComplex
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.Pushforward.Comparison
public import ReasLib.Topology.Presheaf.Cech.Coordinates

/-!
# Module-valued Čech resolutions on schemes

An indexed family of opens determines a functorial complex of module sheaves.  Its terms are
products of the restrictions to finite intersections, pushed forward to the ambient scheme.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped BigOperators

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} {ι : Type u}
variable [HasProducts X.Modules]

/-- The pushed-forward restriction belonging to one tuple of members of an open family. -/
abbrev openCoverModuleCechSummand
    (𝒰 : ι → X.Opens) (ℱ : X.Modules) (p : ℕ) :
    (Fin (p + 1) → ι) → X.Modules :=
  fun σ ↦
    (RingedSpace.modulePushforwardFromOpen
      (TopCat.Presheaf.Cech.intersection 𝒰 σ)).obj
        ((RingedSpace.moduleRestrictionToOpen X.toRingedSpace
          (TopCat.Presheaf.Cech.intersection 𝒰 σ)).obj ℱ)

/-- The product of pushed-forward restrictions over all tuples of a fixed length. -/
abbrev openCoverModuleCechTerm
    (𝒰 : ι → X.Opens) (ℱ : X.Modules) (p : ℕ) : X.Modules :=
  ∏ᶜ openCoverModuleCechSummand 𝒰 ℱ p

/-- Omitting an entry of a tuple induces the corresponding restriction morphism. -/
abbrev openCoverModuleCechRestriction
    (𝒰 : ι → X.Opens) (ℱ : X.Modules) {p : ℕ}
    (σ : Fin (p + 2) → ι) (j : Fin (p + 2)) :
    openCoverModuleCechSummand 𝒰 ℱ p (σ ∘ j.succAboveEmb) ⟶
      openCoverModuleCechSummand 𝒰 ℱ (p + 1) σ :=
  RingedSpace.OpenSubspace.Pushforward.restrictionMap
    (TopCat.Presheaf.Cech.intersection_le_succAbove 𝒰 σ j) ℱ

/-- The alternating Čech differential between consecutive product terms. -/
noncomputable def openCoverModuleCechDifferential
    (𝒰 : ι → X.Opens) (ℱ : X.Modules) (p : ℕ) :
    openCoverModuleCechTerm 𝒰 ℱ p ⟶ openCoverModuleCechTerm 𝒰 ℱ (p + 1) :=
  Pi.lift fun σ : Fin (p + 2) → ι ↦
    ∑ j : Fin (p + 2),
      (-1 : ℤ) ^ (j : ℕ) •
        (Pi.π (openCoverModuleCechSummand 𝒰 ℱ p) (σ ∘ j.succAboveEmb) ≫
          openCoverModuleCechRestriction 𝒰 ℱ σ j)

/-- A module morphism induces a morphism on every pushed-forward restriction summand. -/
abbrev openCoverModuleCechSummandMap
    (𝒰 : ι → X.Opens) {ℱ 𝒢 : X.Modules} (φ : ℱ ⟶ 𝒢) (p : ℕ)
    (σ : Fin (p + 1) → ι) :
    openCoverModuleCechSummand 𝒰 ℱ p σ ⟶
      openCoverModuleCechSummand 𝒰 𝒢 p σ :=
  (RingedSpace.moduleRestrictionToOpen X.toRingedSpace
      (TopCat.Presheaf.Cech.intersection 𝒰 σ) ⋙
    RingedSpace.modulePushforwardFromOpen
      (TopCat.Presheaf.Cech.intersection 𝒰 σ)).map φ

/-- A module morphism induces a morphism between every pair of Čech terms. -/
noncomputable def openCoverModuleCechTermMap
    (𝒰 : ι → X.Opens) {ℱ 𝒢 : X.Modules} (φ : ℱ ⟶ 𝒢) (p : ℕ) :
    openCoverModuleCechTerm 𝒰 ℱ p ⟶ openCoverModuleCechTerm 𝒰 𝒢 p :=
  Limits.Pi.map fun σ ↦ openCoverModuleCechSummandMap 𝒰 φ p σ

/-- The degree-zero map from a module to the product of its pushed-forward restrictions. -/
noncomputable def openCoverModuleCechAugmentationMap
    (𝒰 : ι → X.Opens) (ℱ : X.Modules) :
    ℱ ⟶ openCoverModuleCechTerm 𝒰 ℱ 0 :=
  Pi.lift fun σ : Fin 1 → ι ↦
    (RingedSpace.OpenSubspace.Pushforward.adjunction X.toRingedSpace
      (TopCat.Presheaf.Cech.intersection 𝒰 σ)).unit.app ℱ

end AlgebraicGeometry.Scheme
