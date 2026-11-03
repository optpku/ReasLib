/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Ideal.AssociatedPrime.Embedded
import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.Tactic.CrossRefAttribute

/-!
# Associated primes of quotients without embedded primes

@stack 031T
-/

@[expose] public section

universe u

namespace associatedPrimes.Quotient

variable {R : Type u} [CommRing R] [IsNoetherianRing R]

end associatedPrimes.Quotient
