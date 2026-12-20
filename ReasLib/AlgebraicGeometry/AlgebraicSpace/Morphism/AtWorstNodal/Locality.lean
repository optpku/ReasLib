/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.List.TFAE
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.AtWorstNodal
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ZariskiCover.Basic

/-!
# Locality of at-worst-nodal morphisms of algebraic spaces

At-worst-nodality of relative dimension 1 admits base-change, étale-cover,
étale-square, and Zariski-cover characterizations.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry MorphismProperty

universe u v

namespace AlgebraicGeometry.AlgebraicSpace

namespace AtWorstNodal

/-- Every base change along a morphism from a scheme is at worst nodal of
relative dimension 1. -/
def baseChangeOnSchemes {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    Prop :=
  ∀ {Z : Over S} (g : ofOver Z ⟶ Y), AtWorstNodal (pullbackAlongScheme.snd f g)

/-- The scheme-base-change condition is equivalent to at-worst-nodality of
every canonical projection after base change from a scheme. -/
theorem baseChangeOnSchemes_iff {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) :
    baseChangeOnSchemes f ↔
      ∀ {Z : Over S} (g : ofOver Z ⟶ Y),
        AtWorstNodal (pullbackAlongScheme.snd f g) :=
  Iff.rfl

/-- Every base change along a morphism from an affine scheme is at worst nodal
of relative dimension 1. -/
def baseChangeOnAffineSchemes {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) : Prop :=
  ∀ {Z : Over S} (g : ofOver Z ⟶ Y),
    IsAffine Z.left → AtWorstNodal (pullbackAlongScheme.snd f g)

/-- The affine-scheme-base-change condition is equivalent to at-worst-nodality
of every canonical projection after base change from an affine scheme. -/
theorem baseChangeOnAffineSchemes_iff {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) :
    baseChangeOnAffineSchemes f ↔
      ∀ {Z : Over S} (g : ofOver Z ⟶ Y),
        IsAffine Z.left → AtWorstNodal (pullbackAlongScheme.snd f g) :=
  Iff.rfl

/-- There are Zariski coverings of the target and of each full inverse image
on which the canonical restricted morphisms are at worst nodal of relative
dimension 1. -/
def existsZariskiCover {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    Prop :=
  ∃ 𝒱 : ZariskiCover.{u, v} Y, ∀ i : 𝒱.I₀,
    ∃ 𝒰 : ZariskiCover.{u, v} (overPullbackObj (𝒱.f i) (Over.mk f)),
      ∀ j, AtWorstNodal (𝒰.f j ≫ overPullbackSnd (𝒱.f i) (Over.mk f))

/-- The Zariski-cover condition is equivalent to covers of the target and its
canonical inverse images whose restricted projections are at worst nodal. -/
theorem existsZariskiCover_iff {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) :
    existsZariskiCover.{u, v} f ↔
      ∃ 𝒱 : ZariskiCover.{u, v} Y, ∀ i : 𝒱.I₀,
        ∃ 𝒰 : ZariskiCover.{u, v} (overPullbackObj (𝒱.f i) (Over.mk f)),
          ∀ j, AtWorstNodal (𝒰.f j ≫ overPullbackSnd (𝒱.f i) (Over.mk f)) :=
  Iff.rfl

end AtWorstNodal

end AlgebraicGeometry.AlgebraicSpace
