/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.LocalizedModule.AtPrime
public import ReasLib.RingTheory.Module.Support.FiniteLength

/-!
# Localization at a prime and module support

This module re-exports localization of a module at the complement of a prime ideal.
It also brings together the definitions of module length and support on the prime
spectrum through the finite-length support import.
-/

@[expose] public section

universe u v

namespace Module.PrimeSpan

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

end Module.PrimeSpan
