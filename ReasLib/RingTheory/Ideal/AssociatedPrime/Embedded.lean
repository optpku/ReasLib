/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Ideal.AssociatedPrime.Module

@[expose] public section

/-!
# Embedded Associated Primes

The embedded associated primes of a module are its associated primes that are
not minimal among the associated primes. The corresponding notion for a ring
uses the ring as a module over itself.
-/

universe u v

section

variable (R : Type u) (M : Type v) [CommRing R] [AddCommGroup M] [Module R M]

/-- The embedded associated primes of the `R`-module `M` are its associated
primes that are not minimal among its associated primes. -/
@[stacks 02M5]
def embeddedAssociatedPrimes : Set (Ideal R) :=
  { p |
    p ∈ associatedPrimesOfModule R M ∧
      ¬ Minimal (· ∈ associatedPrimesOfModule R M) p }

end

section

variable (R : Type u) [CommRing R]

/-- The embedded primes of `R` are the embedded associated primes of `R`
viewed as a module over itself. -/
@[stacks 02M5]
abbrev embeddedPrimes : Set (Ideal R) :=
  embeddedAssociatedPrimes R R

end

namespace embeddedAssociatedPrimes

variable {R : Type u} [CommRing R] [IsNoetherianRing R]
variable {M : Type v} [AddCommGroup M] [Module R M] [Module.Finite R M]

end embeddedAssociatedPrimes
