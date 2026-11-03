/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.LocalizedModule.Submodule
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Ideal.AssociatedPrime.Embedded.Quotient

@[expose] public section

/-!
# Localizing the Quotient without Embedded Primes

@stack 02M7
-/

universe u v

namespace Module.embeddedPrimeFreeSubmodule

variable (R : Type u) [CommRing R] [IsNoetherianRing R]
variable (M : Type v) [AddCommGroup M] [Module R M] [Module.Finite R M]

end Module.embeddedPrimeFreeSubmodule
