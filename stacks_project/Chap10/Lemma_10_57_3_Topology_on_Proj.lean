/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.RingTheory.GradedAlgebra.Radical
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Lemma 10.57.3 (Topology on Proj)

The standard-open, closed-set, affine-chart, and non-quasi-compactness properties of `Proj`.

@stack 00JP
-/

open AlgebraicGeometry ProjectiveSpectrum

universe u v

section ProjectiveSpectrumTopology

variable {A : Type u} {σ : Type v}
variable [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

/- Lemma 10.57.3 (Topology on Proj) (1): every `D₊(f)` is open. -/
#check @ProjectiveSpectrum.isOpen_basicOpen

/- Lemma 10.57.3 (Topology on Proj) (2): `D₊(f f') = D₊(f) ∩ D₊(f')`. -/
#check @ProjectiveSpectrum.basicOpen_mul

/- Lemma 10.57.3 (Topology on Proj) (5): the standard opens form a basis. -/
#check @AlgebraicGeometry.Proj.isBasis_basicOpen

/- Lemma 10.57.3 (Topology on Proj) (6): a positive-degree standard open is canonically
isomorphic to the spectrum of the degree-zero homogeneous localization. Together with Lemma
10.57.2, this gives the two homeomorphisms through the homogeneous primes of `A_f`. -/
#check @AlgebraicGeometry.Proj.basicOpenIsoSpec

end ProjectiveSpectrumTopology

namespace MvPolynomial

-- The source's concrete example uses the standard total-degree grading, one of several possible
-- gradings on an infinite-variable polynomial ring.
attribute [local instance] MvPolynomial.gradedAlgebra

end MvPolynomial

section ProjectiveSpectrumClosedSets

variable {A : Type u} {σ : Type v}
variable [CommRing A] [SetLike σ A] [AddSubmonoidClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

/- Lemma 10.57.3 (Topology on Proj) (8): every `V₊(I)` is closed. -/
#check @ProjectiveSpectrum.isClosed_zeroLocus

end ProjectiveSpectrumClosedSets
