/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Ideals after principal localization

This leaf records the ideal-theoretic criterion for an ideal to become the
unit ideal after localizing away from one element, together with the prime
carrier used by relative product localizations.

@stack 0H7N
@stack 077H
-/

@[expose] public section

universe u

namespace Ideal

variable {R : Type u} [CommSemiring R]

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- The prime carrier in `Localization.Away ((algebraMap R S f) * g)` obtained by mapping
`q : Ideal S` along the canonical localization map. -/
@[stacks 077H "localized prime carrier"]
def mapAwayMul (q : Ideal S) (f : R) (g : S) :
    Ideal (Localization.Away ((algebraMap R S f) * g)) :=
  q.map (algebraMap S (Localization.Away ((algebraMap R S f) * g)))

end Ideal
