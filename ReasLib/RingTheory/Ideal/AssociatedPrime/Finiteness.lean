/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
public import ReasLib.RingTheory.Ideal.AssociatedPrime.Module
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Finiteness of exact associated primes

The exact-annihilator associated primes of a finite module over a Noetherian ring form a finite
set. A Noetherian ring with infinite maximal spectrum also has a non-zero-divisor that is not a
unit.
-/

universe u v

namespace associatedPrimesOfModule

variable {R : Type u} [CommRing R] [IsNoetherianRing R]
variable {M : Type v} [AddCommGroup M] [Module R M] [Module.Finite R M]

end associatedPrimesOfModule

namespace nonZeroDivisors

variable {R : Type u} [CommRing R] [IsNoetherianRing R]

end nonZeroDivisors
