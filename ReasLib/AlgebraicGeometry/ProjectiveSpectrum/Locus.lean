/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Topology
public import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Points of the projective spectrum in the prime spectrum

For a graded commutative ring `A`, `ProjectiveSpectrum.toPrimeSpectrum`
sends a projective spectrum point to the point of `Spec A` given by its
underlying prime ideal, forgetting the homogeneity and the avoidance of
the irrelevant ideal.
-/

@[expose] public section

universe u v

namespace ProjectiveSpectrum

variable {A : Type u} {σ : Type v}
variable [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- The underlying prime spectrum point associated to a point of the projective spectrum. -/
def toPrimeSpectrum (x : ProjectiveSpectrum 𝒜) : PrimeSpectrum A :=
  { asIdeal := x.asHomogeneousIdeal.toIdeal
    isPrime := x.isPrime }

end ProjectiveSpectrum
