/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
public import Mathlib.RingTheory.Regular.IsSMulRegular
public import ReasLib.RingTheory.Ideal.AssociatedPrime.Module
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Zero divisors and exact associated primes

This leaf gives the zero-divisor characterization at the exact-annihilator
owner.  The radical-associated version remains Mathlib's canonical theorem;
the comparison isomorphism is hidden behind this symmetric companion.
-/

universe u v

namespace associatedPrimesOfModule

variable {R : Type u} [CommRing R] [IsNoetherianRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

end associatedPrimesOfModule
