/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Topology
public import Mathlib.RingTheory.Spectrum.Prime.Topology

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
