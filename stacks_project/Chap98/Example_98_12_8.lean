/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Factorization
public import ReasLib.AlgebraicGeometry.GroupoidsOver.VersalAt.GRingNecessity.Basic
public import ReasLib.AlgebraicGeometry.GroupoidsOver.VersalAt.GRingNecessity

/-! # Necessity of the G-ring hypothesis for approximating versal objects -/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry IsLocalRing
open AlgebraicGeometry.GroupoidsOver
open AlgebraicGeometry.GroupoidsOver.Factorization
open AlgebraicGeometry.GroupoidsOver.ApproximateVersalNecessity
open AlgebraicGeometry.Groupoids.Hom
open CategoryTheory.FiberedCategoryOver.Groupoids
open PrimeSpectrum Algebra.IsSmoothAt

universe u

/- Example 98.12.8. Universal approximation of the characteristic formal objects
forces the local ring at the chosen maximal ideal to be a G-ring. -/

#check (AlgebraicGeometry.GroupoidsOver.Factorization.factorsThroughFunctor :
  ∀ {S S' : Scheme.{u}} (f : S' ⟶ S),
    (Over S)ᵒᵖ ⥤ Type u)

#check (AlgebraicGeometry.GroupoidsOver.ApproximateVersalNecessity.coproduct :
  ∀ {Λ : Type u} [CommRing Λ] (m : MaximalSpectrum Λ) (C : Type u) [CommRing C],
    Scheme.{u})

#check (AlgebraicGeometry.GroupoidsOver.ApproximateVersalNecessity.coproductToS :
  ∀ {Λ : Type u} [CommRing Λ] (m : MaximalSpectrum Λ) (C : Type u) [CommRing C]
    [Algebra Λ C],
    coproduct m C ⟶ Spec (CommRingCat.of Λ))

