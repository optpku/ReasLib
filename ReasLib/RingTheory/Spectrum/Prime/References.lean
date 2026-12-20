/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/RingTheory/Ideal/IdempotentFG.lean
  StacksCore/RingTheory/Ideal/MinimalPrime/Basic.lean
  StacksCore/RingTheory/Ideal/Quotient/Int.lean
  StacksCore/RingTheory/PrincipalIdealDomain.lean
  StacksCore/RingTheory/Spectrum/Prime/Basic.lean
  StacksCore/RingTheory/Spectrum/Prime/RingHom.lean
-/

module

public import Mathlib.RingTheory.Ideal.IdempotentFG
public import Mathlib.RingTheory.Ideal.Int
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.Spectrum.Prime.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Defs
public import Mathlib.RingTheory.Spectrum.Prime.RingHom
import ReasLib.Tactic.StacksAttribute

/-! # Stacks Project references for ideals and prime spectra -/

add_to_stacks 00DZ PrimeSpectrum
add_to_stacks 00DZ PrimeSpectrum.zeroLocus

add_to_stacks 00E0 "3" Ideal.nonempty_minimalPrimes
add_to_stacks 00E0 "4" Ideal.exists_minimalPrimes_le
add_to_stacks 00E0 "1" PrimeSpectrum.isEmpty_iff_subsingleton
add_to_stacks 00E0 "5" PrimeSpectrum.zeroLocus_span
add_to_stacks 00E0 "6" PrimeSpectrum.zeroLocus_radical
add_to_stacks 00E0 "8" PrimeSpectrum.zeroLocus_empty_iff_eq_top
add_to_stacks 00E0 "9" PrimeSpectrum.zeroLocus_inf
add_to_stacks 00E0 "10" PrimeSpectrum.zeroLocus_iUnion

add_to_stacks 00E7 "(1) ⇔ (5): `𝔭` is in the image of `Spec S → Spec R` iff `𝔭 = φ⁻¹(𝔭S)`."
  PrimeSpectrum.mem_range_comap_iff
add_to_stacks 00E7 "(1) ⇔ (2): `𝔭` is in the image of `Spec S → Spec R` iff the fibre `κ(𝔭) ⊗[R]
  S` is nonzero. The tag writes the tensor product in the other order."
  PrimeSpectrum.nontrivial_iff_mem_rangeComap

add_to_stacks 00EH "(1)" Ideal.isIdempotentElem_iff_of_fg

add_to_stacks 09FH Int.ideal_span_isMaximal_of_prime

add_to_stacks 09FI "first part" PrincipalIdealRing.isMaximal_of_irreducible

add_to_stacks 0B7C IsLocalHom.of_comap_surjective
