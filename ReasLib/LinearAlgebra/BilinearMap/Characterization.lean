/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Characterizing unbundled bilinear maps

The preferred data owner remains `M →ₗ[R] N →ₗ[R] P`.  This leaf provides a
small predicate-level bridge for functions that are presented unbundled and
must be checked one argument at a time.
-/

universe u v w x

namespace IsBilinearMap

variable {R : Type u} {M : Type v} {N : Type w} {P : Type x}
variable [CommSemiring R]
variable [AddCommMonoid M] [Module R M]
variable [AddCommMonoid N] [Module R N]
variable [AddCommMonoid P] [Module R P]

/- Proof strategy: use `IsBilinearMap.toLinearMap` in the forward direction;
in the reverse direction, assemble the four structure fields from the two
families of `IsLinearMap` laws. -/

/- Proof strategy: specialize `iff_isLinearMap` to `Function.curry f`. -/

end IsBilinearMap
