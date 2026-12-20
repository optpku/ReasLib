/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ChangeOfBase
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.AffineEtaleZariskiCover
public import Mathlib.Data.List.TFAE

/-!
# Characterizations of Zariski-local quasi-separatedness

Relative Zariski-local quasi-separatedness of an algebraic space is equivalent to the absolute
notion, and to the existence of a Zariski covering by open subspaces each admitting a
quasi-compact surjective étale atlas from an affine scheme, optionally mapping into an affine
open of the base.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} (X : AlgebraicSpace S)

/-- An algebraic space admits a Zariski covering by open subspaces each having a quasi-compact
surjective étale morphism from an affine scheme. -/
def HasQuasiCompactAffineEtaleZariskiCover : Prop :=
  ∃ (𝒰 : ZariskiCover.{u, u} X) (U : 𝒰.I₀ → Over S) (φ : ∀ i, ofOver (U i) ⟶ 𝒰.X i),
    ∀ i, IsAffine (U i).left ∧
      (MorphismProperty.over (@Etale)).presheaf (φ i) ∧
      Presheaf.IsLocallySurjective (Scheme.etaleTopology.over S) (φ i) ∧
      (MorphismProperty.over (@QuasiCompact)).presheaf (φ i)

/-- An algebraic space admits a Zariski covering by open subspaces each having a quasi-compact
surjective étale morphism from an affine scheme mapping into an affine open of the base. -/
def HasQuasiCompactAffineEtaleZariskiCoverOnAffineBase : Prop :=
  ∃ 𝒰 : AffineEtaleZariskiCover.{u} X,
    ∀ i, (MorphismProperty.over (@QuasiCompact)).presheaf (𝒰.atlas i)

/-- An algebraic space has a quasi-compact affine étale Zariski cover precisely when there is a
Zariski covering with affine, étale locally surjective, quasi-compact atlases. -/
theorem hasQuasiCompactAffineEtaleZariskiCover_iff :
    HasQuasiCompactAffineEtaleZariskiCover X ↔
      ∃ (𝒰 : ZariskiCover.{u, u} X) (U : 𝒰.I₀ → Over S) (φ : ∀ i, ofOver (U i) ⟶ 𝒰.X i),
        ∀ i, IsAffine (U i).left ∧
          (MorphismProperty.over (@Etale)).presheaf (φ i) ∧
          Presheaf.IsLocallySurjective (Scheme.etaleTopology.over S) (φ i) ∧
          (MorphismProperty.over (@QuasiCompact)).presheaf (φ i) :=
  Iff.rfl

/-- An algebraic space has a quasi-compact affine étale Zariski cover on an affine base precisely
when such a cover has affine, étale locally surjective, quasi-compact atlases whose structure
morphisms land in the chosen affine opens of the base. -/
theorem hasQuasiCompactAffineEtaleZariskiCoverOnAffineBase_iff :
    HasQuasiCompactAffineEtaleZariskiCoverOnAffineBase X ↔
      ∃ 𝒰 : AffineEtaleZariskiCover.{u} X,
        ∀ i, IsAffine (𝒰.affine i).left ∧
          (MorphismProperty.over (@Etale)).presheaf (𝒰.atlas i) ∧
          Presheaf.IsLocallySurjective (Scheme.etaleTopology.over S) (𝒰.atlas i) ∧
          (MorphismProperty.over (@QuasiCompact)).presheaf (𝒰.atlas i) ∧
          IsAffineOpen (𝒰.targetOpen i) ∧
          Set.range (𝒰.affine i).hom ⊆ 𝒰.targetOpen i := by
  constructor
  · rintro ⟨𝒰, h⟩
    exact ⟨𝒰, fun i ↦ ⟨𝒰.isAffine i, 𝒰.etale i, 𝒰.locallySurjective i, h i,
      𝒰.isAffineOpen_targetOpen i, 𝒰.range_subset_targetOpen i⟩⟩
  · rintro ⟨𝒰, h⟩
    exact ⟨𝒰, fun i ↦ (h i).2.2.2.1⟩

/-- Forgetting the chosen affine opens of the base gives a quasi-compact affine étale Zariski
cover. -/
theorem HasQuasiCompactAffineEtaleZariskiCoverOnAffineBase.to_hasQuasiCompactAffineEtaleZariskiCover
    (h : HasQuasiCompactAffineEtaleZariskiCoverOnAffineBase X) :
    HasQuasiCompactAffineEtaleZariskiCover X := by
  rcases h with ⟨𝒰, h⟩
  exact ⟨𝒰.cover, 𝒰.affine, 𝒰.atlas,
    fun i ↦ ⟨𝒰.isAffine i, 𝒰.etale i, 𝒰.locallySurjective i, h i⟩⟩

end AlgebraicGeometry.AlgebraicSpace
