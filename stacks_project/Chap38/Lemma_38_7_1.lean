/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Localization.ClosedFiber
import StacksCheckRecall

@[expose] public section

universe u v w

namespace Module.ClosedFiberLocalization

variable {R : Type u} {S : Type v} {N : Type w}
variable [CommRing R] [CommRing S] [Algebra R S] [IsLocalRing R]
variable [AddCommGroup N] [Module S N]
variable [IsNoetherianRing
  (S ⧸ Ideal.map (algebraMap R S) (IsLocalRing.maximalIdeal R))]
variable [Module.Finite
  (S ⧸ Ideal.map (algebraMap R S) (IsLocalRing.maximalIdeal R))
  (N ⧸ (Ideal.map (algebraMap R S) (IsLocalRing.maximalIdeal R) •
    (⊤ : Submodule S N)))]

/- Lemma 38.7.1 (1): localizing `S` at the elements acting regularly on the closed-fiber
module gives a semilocal ring. -/

/- Lemma 38.7.1 (2): the primes obtained by contraction from the localization are exactly
the primes of `S` contained in an associated prime of the closed-fiber module. -/

/- Lemma 38.7.1 (3): every maximal ideal of the regular-element localization contracts
from an associated prime of the closed-fiber module over the closed-fiber ring. -/

end Module.ClosedFiberLocalization
