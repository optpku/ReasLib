/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Depth

@[expose] public section

/-!
# Depth and Linear Equivalences

@stack 00LI

Module depth is invariant under a change of the module by a linear equivalence.
-/

universe u v w

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]
variable {N : Type w} [AddCommGroup N] [Module R N]

namespace LinearEquiv

section Local

variable [IsLocalRing R]

end Local

end LinearEquiv
