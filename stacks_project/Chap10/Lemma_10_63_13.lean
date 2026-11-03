/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Ideal.AssociatedPrime.Restriction
import StacksCheckRecall

/-!
# Lemma 10.63.13

@stack 05DZ
-/

@[expose] public section

/- Lemma 10.63.13 (Stacks 05DZ): restriction of scalars along a Noetherian
scalar ring identifies associated primes with the contractions of associated
primes over that scalar ring. -/

universe u v w

section

variable {R : Type u} {S : Type v} {M : Type w}
variable [CommRing R] [CommRing S] [Algebra R S]
variable [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
variable [IsNoetherianRing S]

end
