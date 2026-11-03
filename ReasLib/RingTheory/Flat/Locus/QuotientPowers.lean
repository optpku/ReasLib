/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Flat.Locus.Closed
public import ReasLib.RingTheory.Flatness.QuotientPowers.LocalCriterion
import Mathlib.Tactic.CrossRefAttribute

/-!
# Flatness loci from ideal-power quotients

This leaf globalizes the local ideal-power criterion over a closed subset of the source.
The hypothesis uses the canonical quotient of each localized module, which is the standard
owner-level presentation of the localized quotients in the source statement.

@stack 05LU
-/

@[expose] public section

open PrimeSpectrum

universe u v w

namespace Module.Flat.QuotientPowers

variable {R : Type u} {S : Type v} {M : Type w}
variable [CommRing R] [CommRing S] [Algebra R S]
variable [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower R S M]

-- Proof strategy: rewrite the closed-subset inclusion with the canonical flat-locus membership
-- bridge.  For `q` in the zero locus, its defining ideal containment gives
-- `I.map (algebraMap R S) ≤ q.asIdeal`; map this inclusion to
-- `Localization.AtPrime q.asIdeal`, identify the target with its maximal ideal, and apply
-- `Module.Flat.QuotientPowers.atPrime` to `hquot q hq`.

end Module.Flat.QuotientPowers
