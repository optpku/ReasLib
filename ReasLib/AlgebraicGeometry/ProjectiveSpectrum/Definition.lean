/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Topology

/-!
# The homogeneous spectrum

For an `ℕ`-graded commutative ring, `ProjectiveSpectrum.homogeneousSpectrum`
presents the points of the projective spectrum as a subset of the homogeneous
ideals. Membership means that the underlying ideal is prime and does not
contain the irrelevant ideal.
-/

@[expose] public section

namespace ProjectiveSpectrum

variable {A σ : Type*} [CommRing A] [SetLike σ A] [AddSubmonoidClass σ A]

/-- The homogeneous spectrum of a graded commutative ring is the set of homogeneous prime
ideals that do not contain the irrelevant ideal. -/
def homogeneousSpectrum (𝒜 : ℕ → σ) [GradedRing 𝒜] : Set (HomogeneousIdeal 𝒜) :=
  {primeIdeal | primeIdeal.toIdeal.IsPrime ∧ ¬ HomogeneousIdeal.irrelevant 𝒜 ≤ primeIdeal}

end ProjectiveSpectrum
