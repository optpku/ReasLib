/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.Polynomial.IrreducibleRing
public import Mathlib.RingTheory.Spectrum.Prime.RingHom
import StacksCheckRecall

/-!
# Prime ideals of `Z[X]`

@stack 00EZ

Example 10.27.2 classifies the nontrivial primes of `Z[X]` over a nonzero prime and over zero.
The two witness predicates retain the exact generators appearing in the source; polynomial lifting
and Gauss-lemma calculations are proof infrastructure.
-/

@[expose] public section

open Polynomial PrimeSpectrum

section

variable (p : PrimeSpectrum ℤ[X])

/-- A polynomial witnessing the nonzero fiber description `p = (q, f)`. -/
def IsPrimeFiberGenerator (p : PrimeSpectrum ℤ[X]) (q : ℕ) (f : ℤ[X]) : Prop :=
  Irreducible (f.map (Int.castRingHom (ZMod q))) ∧
    p.asIdeal = Ideal.span ({C (q : ℤ), f} : Set ℤ[X])

/-- A nonconstant polynomial generating a prime in the zero fiber. -/
def IsZeroFiberGenerator (p : PrimeSpectrum ℤ[X]) (f : ℤ[X]) : Prop :=
  0 < f.natDegree ∧ p.asIdeal = Ideal.span ({f} : Set ℤ[X])

end

#check @PrimeSpectrum.comap
#check @Polynomial.map
#check @Ideal.span
