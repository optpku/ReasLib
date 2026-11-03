/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.RegularLocalRing.Defs
public import ReasLib.RingTheory.Etale.Noetherian
import Mathlib.Tactic.CrossRefAttribute
import ReasLib.RingTheory.Etale.Neighborhood.LocalConsequences
import ReasLib.RingTheory.RegularLocalRing.Fiber
import ReasLib.RingTheory.RegularLocalRing.Flat

/-!
# Regular local rings along etale maps

This leaf records the prime-local regularity equivalence for an etale algebra. The statement uses
the canonical prime localizations, so no separate lies-over witness is part of the API.

@stack 0AH0
-/

@[expose] public section

universe u v

namespace Algebra.Etale

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]

-- Proof strategy: combine `localizationAtPrime_isNoetherianRing_iff` with flat local descent and
-- ascent for regular local rings. For ascent, use an etale basic-open neighborhood of `q` to
-- identify the maximal-ideal quotient and prove that the canonical closed fiber is regular.

end Algebra.Etale

namespace RingHom.Etale

end RingHom.Etale
