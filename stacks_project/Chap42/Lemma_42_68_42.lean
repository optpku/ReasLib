/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.RingTheory.Module.Support.PrimeSpan

universe u v

namespace Module

variable (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
variable (M : Type v) [AddCommGroup M] [Module R M] [Module.Finite R M]

/- Lemma 42.68.42: at a minimal point of the support, a finite module admits a finite family
whose terminal span quotient avoids that point, whose successive span quotients are copies of
the corresponding prime quotient, and whose cardinality is the localized length. -/

/- The cardinality conclusion only needs the terminal support and successive-factor
hypotheses. -/

end Module
