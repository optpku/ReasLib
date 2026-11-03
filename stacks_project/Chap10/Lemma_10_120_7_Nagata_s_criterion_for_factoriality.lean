/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.UniqueFactorizationDomain.Nagata
import StacksCheckRecall

/-!
# Nagata's criterion for factoriality

@stack 0AFU
-/

@[expose] public section

universe u

variable {A : Type u} [CommRing A] [IsDomain A] {S : Submonoid A}

/- Lemma 10.120.7 (Stacks `0AFU`) is a source-facing recall of the neutral
Nagata criterion.  The reusable owner is
`UniqueFactorizationMonoid.iff_localization_of_primeGenerated`; its
prime/irreducible localization bridges are exposed in
`UniqueFactorizationMonoid.Localization`. -/

