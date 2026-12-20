/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.RingTheory.RingHom.Syntomic.AtPrime

/-!
# Syntomicity at primes meeting a submonoid
-/

@[expose] public section

universe u v

namespace RingHom

/-- A ring homomorphism is syntomic at every prime of the target that meets a
given submonoid. -/
def SyntomicAtPrimesMeeting {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (f : R →+* S) (M : Submonoid S) : Prop :=
  ∀ q : PrimeSpectrum S, ¬ M ≤ q.asIdeal.primeCompl → f.SyntomicAtPrime q

namespace SyntomicAtPrimesMeeting

end SyntomicAtPrimesMeeting

end RingHom

end
