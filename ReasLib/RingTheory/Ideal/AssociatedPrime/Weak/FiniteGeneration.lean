/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Ideal.AssociatedPrime.Localization
public import ReasLib.RingTheory.Ideal.AssociatedPrime.Weak.Localization
import Mathlib.Tactic.CrossRefAttribute

/-!
# Finitely generated weakly associated primes

This leaf compares exact, radical-based, and weak association when the prime
ideal is finitely generated, together with the corresponding Noetherian set
equalities.
-/

@[expose] public section

universe u v

section

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

namespace Ideal.IsAssociatedToModule

end Ideal.IsAssociatedToModule

namespace IsAssociatedPrime

end IsAssociatedPrime

namespace associatedPrimes

end associatedPrimes

namespace associatedPrimesOfModule

end associatedPrimesOfModule

end
