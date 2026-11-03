/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.CohenMacaulay.SerreCondition
public import ReasLib.RingTheory.Ideal.AssociatedPrime.Quotient.Minimal
public import ReasLib.RingTheory.Ideal.Principal.Height
import Mathlib.Tactic.CrossRefAttribute

/-!
# Associated primes of principal quotients

The absence of embedded primes and the height calculation are deliberately separate: the first
does not require the principal ideal to be nonzero, while the second does.

@stack 031T
-/

@[expose] public section

universe u

namespace embeddedAssociatedPrimes

variable {R : Type u} [CommRing R] [IsDomain R] [R ⊧ (S₂)]

end embeddedAssociatedPrimes

namespace associatedPrimes.Quotient

variable {R : Type u} [CommRing R] [IsDomain R] [R ⊧ (S₂)]

end associatedPrimes.Quotient
