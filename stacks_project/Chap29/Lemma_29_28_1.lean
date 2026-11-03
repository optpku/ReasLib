/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiberDimension.FiniteType

@[expose] public section

open AlgebraicGeometry

universe u v

#check (AlgebraicGeometry.Scheme.Hom.fiberStalkAt :
  ∀ {X S : Scheme.{u}} (f : X ⟶ S) (x : X), CommRingCat)

#check (AlgebraicGeometry.Scheme.Hom.residueFieldTrdegAt :
  ∀ {X S : Scheme.{u}} (f : X ⟶ S) (x : X), ℕ)

#check (AlgebraicGeometry.Scheme.Hom.stalkAlgebra :
  ∀ {X S : Scheme.{u}} (f : X ⟶ S) (x : X),
    Algebra (S.presheaf.stalk (f x)) (X.presheaf.stalk x))

#check (relativeDimensionAtWith :
  ∀ (R : Type u) [CommRing R] (S : Type v) [CommRing S]
    (algebra : Algebra R S) (q : PrimeSpectrum S), WithBot ℕ∞)

#check (AlgebraicGeometry.Scheme.Hom.fiberDimensionAt :
  ∀ {X S : Scheme.{u}} (f : X ⟶ S) (x : X), WithBot ℕ∞)

/- Lemma 29.28.1: for a locally finite type morphism, the local dimension of the fibre at its
distinguished point is the Krull dimension of the fibre stalk plus the transcendence degree of the
source residue field over the base residue field. -/

