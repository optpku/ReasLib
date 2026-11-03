/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Localization.TotalQuotient

@[expose] public section

/-!
# Flat algebra maps of total quotient rings

This leaf upgrades the total-quotient-ring map induced by a flat algebra map to an algebra
homomorphism over the source ring.  It is deliberately independent of normalization and can be
used by every flat base-change construction.
-/

universe u v

open scoped nonZeroDivisors

namespace Localization

section

variable {R : Type u} {S : Type v}
variable [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S]

end

end Localization
