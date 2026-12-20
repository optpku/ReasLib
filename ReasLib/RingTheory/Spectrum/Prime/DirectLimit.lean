/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Colimit.Ring
public import Mathlib.RingTheory.Spectrum.Prime.RingHom

/-!
# Inverse limits of prime spectra along directed ring systems

Compatible families of primes along a directed system of commutative rings
form the inverse limit of the sets `PrimeSpectrum (A i)`. This type is in
bijection with `PrimeSpectrum` of the directed colimit `Ring.DirectLimit`.
-/

@[expose] public section

universe u v

noncomputable section

namespace PrimeSpectrum

section InverseLimit

variable {ι : Type u} [Preorder ι]
variable (A : ι → Type v) [∀ i, CommRing (A i)]
variable (φ : ∀ i j, i ≤ j → A i →+* A j)

/-- A family of primes is compatible when each transition map pulls the later
prime back to the earlier one. -/
def IsCompatible (p : ∀ i, PrimeSpectrum (A i)) : Prop :=
  ∀ ⦃i j⦄ (hij : i ≤ j), comap (φ i j hij) (p j) = p i

/-- The inverse limit of the sets `PrimeSpectrum (A i)`, realized as compatible
families in the product. -/
def inverseLimit :=
  {p : ∀ i, PrimeSpectrum (A i) // IsCompatible A φ p}

/-- The component of a compatible family at the index `i`. -/
def proj (q : inverseLimit A φ) (i : ι) : PrimeSpectrum (A i) :=
  q.val i

end InverseLimit

section DirectLimit

variable {ι : Type u} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
variable (A : ι → Type v) [∀ i, CommRing (A i)]
variable (φ : ∀ i j, i ≤ j → A i →+* A j)
variable [DirectedSystem A (φ · · ·)]

end DirectLimit

end PrimeSpectrum
