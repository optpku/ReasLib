/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.MorphismFunctor
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u v

#check (AlgebraicGeometry.Proj.degreeOpen :
  ∀ {A : Type u} {σ : Type v} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] (d : ℕ),
    (AlgebraicGeometry.Proj 𝒜).Opens)

#check (AlgebraicGeometry.Proj.DegreeOpenFactorization :
  ∀ {A : Type u} {σ : Type v} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] (Y : AlgebraicGeometry.Scheme.{u}), Type u)

#check (AlgebraicGeometry.Proj.DegreeOpenFactorization.toProj :
  ∀ {A : Type u} {σ : Type v} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] {Y : AlgebraicGeometry.Scheme.{u}}
    (x : AlgebraicGeometry.Proj.DegreeOpenFactorization 𝒜 Y),
    Y ⟶ AlgebraicGeometry.Proj 𝒜)

#check (AlgebraicGeometry.Proj.DegreeOpenFactorization.setoid :
  ∀ {A : Type u} {σ : Type v} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] (Y : AlgebraicGeometry.Scheme.{u}),
    Setoid (AlgebraicGeometry.Proj.DegreeOpenFactorization 𝒜 Y))

#check (AlgebraicGeometry.Proj.DegreeOpenFactorizationClass :
  ∀ {A : Type u} {σ : Type v} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] (Y : AlgebraicGeometry.Scheme.{u}), Type u)

#check (AlgebraicGeometry.Proj.DegreeOpenFactorization.pullback :
  ∀ {A : Type u} {σ : Type v} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] {Y Z : AlgebraicGeometry.Scheme.{u}}
    (f : Y ⟶ Z) (x : AlgebraicGeometry.Proj.DegreeOpenFactorization 𝒜 Z),
    AlgebraicGeometry.Proj.DegreeOpenFactorization 𝒜 Y)

#check (AlgebraicGeometry.Proj.DegreeOpenFactorization.pullback_respects :
  ∀ {A : Type u} {σ : Type v} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] {Y Z : AlgebraicGeometry.Scheme.{u}}
    (f : Y ⟶ Z) {x y : AlgebraicGeometry.Proj.DegreeOpenFactorization 𝒜 Z},
    (AlgebraicGeometry.Proj.DegreeOpenFactorization.setoid 𝒜 Z).r x y →
      (AlgebraicGeometry.Proj.DegreeOpenFactorization.setoid 𝒜 Y).r
        (AlgebraicGeometry.Proj.DegreeOpenFactorization.pullback 𝒜 f x)
        (AlgebraicGeometry.Proj.DegreeOpenFactorization.pullback 𝒜 f y))

#check (AlgebraicGeometry.Proj.degreeOpenFactorizationMap :
  ∀ {A : Type u} {σ : Type v} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜]
    {Y Z : Opposite (AlgebraicGeometry.Scheme.{u})} (f : Y ⟶ Z),
    AlgebraicGeometry.Proj.DegreeOpenFactorizationClass 𝒜 Y.unop ⟶
      AlgebraicGeometry.Proj.DegreeOpenFactorizationClass 𝒜 Z.unop)

/- Lemma 27.12.5: Let `S` be a graded ring and let `X = Proj(S)`. The functor assembled from
the positive-degree charts is represented by `X`. -/

