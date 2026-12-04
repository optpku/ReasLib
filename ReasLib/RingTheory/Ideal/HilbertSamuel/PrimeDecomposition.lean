/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.BigOperators.Finprod
public import ReasLib.RingTheory.Ideal.AssociatedPrime.Filtration
public import ReasLib.RingTheory.Ideal.HilbertSamuel.Exact

/-!
# Prime filtrations and Hilbert--Samuel functions

This module re-exports prime filtrations of modules, whose successive factors are
prime quotients of the base ring, and the Hilbert--Samuel API for short exact
sequences. It also makes finite products available.
-/

@[expose] public section

open scoped BigOperators

universe u v

namespace Ideal.HilbertSamuel

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
variable {M : Type v} [AddCommGroup M] [Module R M] [Module.Finite R M]

end Ideal.HilbertSamuel
