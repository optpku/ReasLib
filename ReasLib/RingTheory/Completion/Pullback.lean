/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Completion.Quotient
public import ReasLib.RingTheory.Pullback.Surjective
import Mathlib.Tactic.CrossRefAttribute

/-!
# Complete Noetherian Surjective Pullbacks

The fiber product of two complete Noetherian local rings over a common quotient is again complete
local and Noetherian.

@stack 09Q8
-/

@[expose] public section

universe u

namespace SurjectiveRingPullbackSituation

variable {R S S' : Type u}
variable [CommRing R] [CommRing S] [CommRing S']
variable [IsCompleteLocalRing S] [IsNoetherianRing S]
variable [IsCompleteLocalRing S'] [IsNoetherianRing S']

end SurjectiveRingPullbackSituation
