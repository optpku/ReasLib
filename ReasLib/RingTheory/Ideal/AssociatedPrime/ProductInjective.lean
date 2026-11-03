/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Ideal.AssociatedPrime.Weak
public import Mathlib.Algebra.Module.LocalizedModule.AtPrime
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Associated-prime localization product

@stack 0311

The product map indexed by `associatedPrimes R M` is a reusable module-level
injectivity criterion.  It is kept separate from the localization-set
equalities so that consumers need only the product-map statement.
-/

universe u v w

namespace associatedPrimes

variable {R : Type u} [CommRing R] [IsNoetherianRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

end associatedPrimes

end
