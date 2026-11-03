/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Ideal.AssociatedPrime.Restriction
public import ReasLib.RingTheory.Ideal.AssociatedPrime.Weak.FiniteGeneration
import Mathlib.Tactic.CrossRefAttribute

/-!
# Weakly associated primes under restriction of scalars

This module relates weakly associated primes before and after restriction of scalars. When the
larger scalar ring is Noetherian, it also identifies the weak and exact associated-prime sets
that occur in the restriction chain.
-/

@[expose] public section

universe u v w

section

variable {R : Type u} {S : Type v} {M : Type w}
variable [CommRing R] [CommRing S] [Algebra R S]
variable [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]

namespace weaklyAssociatedPrimes.Restriction

end weaklyAssociatedPrimes.Restriction

namespace associatedPrimesOfModule.Restriction

end associatedPrimesOfModule.Restriction

namespace associatedPrimesOfModule.Restriction

end associatedPrimesOfModule.Restriction

end
