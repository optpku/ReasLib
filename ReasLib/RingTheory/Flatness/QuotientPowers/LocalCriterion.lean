/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.LocalizedModule.AtPrime
public import Mathlib.RingTheory.Flat.Localization
import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Flatness.LocalCriterion
public import ReasLib.RingTheory.Flatness.QuotientPowers
public import ReasLib.RingTheory.Flatness.QuotientPowers.ClosedFiber
public import ReasLib.RingTheory.Flatness.QuotientPowers.Kernel
public import ReasLib.RingTheory.Ideal.Localization

/-!
# Local criteria from ideal-power quotients

This leaf owns the local and prime-local conclusions attached to the `Module.Flat.QuotientPowers`
predicate.  The quotient-power hypothesis remains explicit; no global flatness or localization
instance is manufactured by the API.

@stack 0523
-/

@[expose] public section

universe u v w

namespace Module.Flat.QuotientPowers

variable {R : Type u} {S : Type v} {M : Type w}
variable [CommRing R] [CommRing S] [Algebra R S]
variable [IsNoetherianRing R] [IsNoetherianRing S]
variable [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower R S M]
variable [Module.Finite S M]

end Module.Flat.QuotientPowers
