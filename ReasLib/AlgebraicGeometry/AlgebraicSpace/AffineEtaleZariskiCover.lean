/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ZariskiCover.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.AffineEtaleCover

/-!
# Affine étale Zariski covers of algebraic spaces

A special Zariski covering of an algebraic space is a covering by open subspaces each of
which admits a surjective étale atlas from a single affine scheme over the base, mapping
into an affine open of the base.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite

noncomputable section

universe u v

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}}

/-- A Zariski covering of an algebraic space whose members each admit a surjective étale
atlas from a single affine scheme over `S`, mapping into an affine open of `S`. -/
structure AffineEtaleZariskiCover (X : AlgebraicSpace S) where
  /-- The underlying Zariski covering. -/
  cover : ZariskiCover X
  /-- The affine scheme over `S` covering each open subspace. -/
  affine : cover.I₀ → Over S
  /-- Each atlas source is an affine scheme. -/
  isAffine : ∀ i, IsAffine (affine i).left
  /-- The étale atlas of each open subspace from its affine scheme. -/
  atlas : ∀ i, ofOver (affine i) ⟶ cover.X i
  /-- Each atlas is representable and étale. -/
  etale : ∀ i, (MorphismProperty.over (@Etale)).presheaf (atlas i)
  /-- Each atlas is étale-locally surjective. -/
  locallySurjective :
    ∀ i, Presheaf.IsLocallySurjective (Scheme.etaleTopology.over S) (atlas i)
  /-- An affine open of `S` containing the image of each affine atlas source. -/
  targetOpen : cover.I₀ → S.Opens
  /-- Each target open of `S` is affine. -/
  isAffineOpen_targetOpen : ∀ i, IsAffineOpen (targetOpen i)
  /-- Each affine atlas source maps into the chosen affine open of `S`. -/
  range_subset_targetOpen : ∀ i, Set.range (affine i).hom ⊆ targetOpen i

namespace AffineEtaleZariskiCover

variable {X : AlgebraicSpace S}

/-- Pack a Zariski covering together with a single affine étale locally surjective atlas of
each member and affine opens of `S` containing the images. -/
def ofFamily (cover : ZariskiCover X) (affine : cover.I₀ → Over S)
    (isAffine : ∀ i, IsAffine (affine i).left)
    (atlas : ∀ i, ofOver (affine i) ⟶ cover.X i)
    (etale : ∀ i, (MorphismProperty.over (@Etale)).presheaf (atlas i))
    (locallySurjective :
      ∀ i, Presheaf.IsLocallySurjective (Scheme.etaleTopology.over S) (atlas i))
    (targetOpen : cover.I₀ → S.Opens)
    (isAffineOpen_targetOpen : ∀ i, IsAffineOpen (targetOpen i))
    (range_subset_targetOpen : ∀ i, Set.range (affine i).hom ⊆ targetOpen i) :
    AffineEtaleZariskiCover X where
  cover := cover
  affine := affine
  isAffine := isAffine
  atlas := atlas
  etale := etale
  locallySurjective := locallySurjective
  targetOpen := targetOpen
  isAffineOpen_targetOpen := isAffineOpen_targetOpen
  range_subset_targetOpen := range_subset_targetOpen

/-- The composite atlas of the `i`-th affine scheme into `X`. -/
def atlasHom (𝒰 : AffineEtaleZariskiCover X) (i : 𝒰.cover.I₀) :
    ofOver (𝒰.affine i) ⟶ X :=
  𝒰.atlas i ≫ 𝒰.cover.f i

end AffineEtaleZariskiCover

end AlgebraicGeometry.AlgebraicSpace
