/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.Topology.Algebra.OpenSubgroup
public import ReasLib.RingTheory.Topology.Adic.Basic

/-!
# Open prime ideals

For a topological commutative ring `A`, `OpenPrime A` is the subspace of
`Spec A` consisting of prime ideals that are open in `A`. These are the
points used to construct the formal spectrum. A continuous ring homomorphism
pulls an open prime back to an open prime by taking the inverse image of
its underlying ideal.
-/

@[expose] public section

universe u

open Topology TopologicalSpace

namespace AlgebraicGeometry.FormalSpectrum

/-- The subspace of the prime spectrum consisting of open prime ideals. -/
abbrev OpenPrime (A : Type u) [CommRing A] [TopologicalSpace A] :=
  {p : PrimeSpectrum A // IsOpen (p.asIdeal : Set A)}

namespace OpenPrime

variable {A : Type u} [CommRing A] [TopologicalSpace A]

/-- The prime-spectrum point underlying an open prime ideal. -/
def toPrimeSpectrum (p : OpenPrime A) : PrimeSpectrum A := p.val

/-- The ideal underlying an open prime. -/
def asIdeal (p : OpenPrime A) : Ideal A := p.toPrimeSpectrum.asIdeal

/-- Pullback of an open prime along a continuous ring homomorphism. -/
def comap {B : Type u} [CommRing B] [TopologicalSpace B] (φ : A →+* B)
    (hφ : Continuous φ) (p : OpenPrime B) : OpenPrime A :=
  ⟨PrimeSpectrum.comap φ p.toPrimeSpectrum,
    Ideal.coe_comap φ p.asIdeal ▸ p.property.preimage hφ⟩

end OpenPrime

end AlgebraicGeometry.FormalSpectrum
