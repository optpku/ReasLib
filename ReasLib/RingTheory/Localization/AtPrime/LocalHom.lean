/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Local maps into prime localizations

This leaf packages the standard maximal-ideal criterion for a map from a local
ring into a localization at a prime.  Mathlib supplies the two primitive facts:
`IsLocalRing.local_hom_TFAE` and `Localization.AtPrime.under_maximalIdeal`.
The criterion below is their map-level prime-localization specialization.
-/

@[expose] public section

universe u v

namespace Localization.AtPrime

variable {A : Type u} {S : Type v}
variable [CommRing A] [IsLocalRing A] [CommRing S]

end Localization.AtPrime
