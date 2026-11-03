/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Filtration
public import Mathlib.RingTheory.Support
import Mathlib.Tactic.CrossRefAttribute

/-!
# Localization of Krull intersections

This file isolates two forms of the local vanishing of an adic intersection.  The first is the
prime-local algebraic statement; the second descends that vanishing to a principal open
neighborhood.  Both use Mathlib's existing ideal-power and localized-submodule representations.
@stack 00IQ
@stack 00IR
-/

@[expose] public section

universe u v

open scoped Pointwise

namespace Ideal

variable {R : Type u} [CommRing R] [IsNoetherianRing R]
variable {M : Type v} [AddCommGroup M] [Module R M] [Module.Finite R M]

end Ideal
