/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Spec
public import Mathlib.Topology.Algebra.OpenSubgroup
public import ReasLib.RingTheory.Topology.Adic.Complete
public import stacks_project.Chap87.«87_2_0_1_LocallyTopologicallyRingedSpace»

/-!
# Formal spectra of admissible topological rings

`Spf A` is the locally topologically ringed space of open primes of an admissible topological
ring `A`, with structure sheaf the inverse limit of the pseudo-discrete structure sheaves of
`Spec (A ⧸ I)` over ideals of definition `I`.
-/

@[expose] public section

universe u

noncomputable section

open CategoryTheory Opposite TopCat Topology TopologicalSpace AlgebraicGeometry
open AlgebraicGeometry.Spec (structureSheaf)

namespace AlgebraicGeometry

/-- An open prime ideal of a topological ring, viewed as a point of a formal spectrum. -/
structure OpenPrime (A : Type u) [CommRing A] [TopologicalSpace A] where
  /-- Underlying prime of the Zariski spectrum. -/
  toPrimeSpectrum : PrimeSpectrum A
  /-- The prime ideal is open in the ambient topology. -/
  isOpen : IsOpen (toPrimeSpectrum.asIdeal : Set A)

namespace OpenPrime

variable {A : Type u} [CommRing A] [TopologicalSpace A]

/-- The underlying ideal of an open prime. -/
def asIdeal (p : OpenPrime A) : Ideal A :=
  p.toPrimeSpectrum.asIdeal

/-- Subspace topology inherited from `PrimeSpectrum A`. -/
instance : TopologicalSpace (OpenPrime A) :=
  TopologicalSpace.induced toPrimeSpectrum inferInstance

/-- Pull back an open prime along a continuous ring homomorphism. -/
def comap {B : Type u} [CommRing B] [TopologicalSpace B] (φ : A →+* B) (hφ : Continuous φ)
    (p : OpenPrime B) : OpenPrime A where
  toPrimeSpectrum := PrimeSpectrum.comap φ p.toPrimeSpectrum
  isOpen := Ideal.coe_comap φ p.asIdeal ▸ p.isOpen.preimage hφ

end OpenPrime

variable {A : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]

namespace Spf

variable {U : Opens (OpenPrime A)}

variable (A) in
/-- Canonical cone from `A` to the inverse system of quotients by ideals of definition. -/
def quotientCone :
    A → ∀ I : Ideal A, TopologicalRing.Ideal.IsIdealOfDefinition I → A ⧸ I :=
  fun a I _ ↦ Ideal.Quotient.mk I a

end Spf

namespace Spf

variable [TopologicalRing.IsAdmissibleRing A]

/-- Continuity of the underlying ring homomorphism of `Spf.map`. -/
theorem map_continuous {B : Type u} [CommRing B] [TopologicalSpace B]
    [TopologicalRing.IsAdmissibleRing B] (φ : A →+* B) (hφ : Continuous φ) :
    Continuous φ :=
  hφ

end Spf

end AlgebraicGeometry
