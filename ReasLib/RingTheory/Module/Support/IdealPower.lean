/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Finiteness.Ideal
public import Mathlib.RingTheory.Support
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Support and ideal powers

This leaf owns the finite-generation criterion relating module support to an ideal's zero locus.
The annihilator formulation is primary because it is independent of a chosen presentation of the
module; the pointwise `(I ^ n) • ⊤ = ⊥` form is the pointwise companion.
-/

@[expose] public section

universe u v

open PrimeSpectrum

namespace Module

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M] [Module.Finite R M]

end Module

end
