/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Data.List.TFAE
public import ReasLib.RingTheory.Flat.Localization.AtPrime
public import ReasLib.RingTheory.Regular.RingMap
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Local criteria for regular ring maps

@stack 07C0

The predicates in this module keep the canonical localized homomorphism on the
public surface and do not register localization algebra structures globally.
-/

namespace RingHom.Regular

universe u v

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

/-- A ring map is regular at every prime of its target. -/
@[stacks 07C0 "regular at target primes"]
def AtPrimes (f : R →+* S) : Prop :=
  ∀ q : PrimeSpectrum S,
    (Localization.localRingHom (q.asIdeal.comap f) q.asIdeal f rfl).Regular

/-- A ring map is regular at every maximal ideal of its target. -/
@[stacks 07C0 "regular at target maximal ideals"]
def AtMaximals (f : R →+* S) : Prop :=
  ∀ m : MaximalSpectrum S,
    (Localization.localRingHom (m.asIdeal.comap f) m.asIdeal f rfl).Regular

variable {f : R →+* S}

variable [IsNoetherianRing S]

end RingHom.Regular
