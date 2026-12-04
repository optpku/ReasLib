/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.FiniteLength.Determinant.Exact.Naturality

/-!
# Exact-sequence determinant equivalences

This module re-exports the determinant-line construction for finite-length modules over
a commutative local ring. The exports include the equivalence relating the determinant
line of the middle term of a short exact sequence to the tensor product of the determinant
lines of its outer terms, and its compatibility with isomorphisms of short exact sequences.
-/

@[expose] public section

universe u v

namespace Module.FiniteLengthDeterminant

variable {R : Type u} [CommRing R] [IsLocalRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

end Module.FiniteLengthDeterminant
