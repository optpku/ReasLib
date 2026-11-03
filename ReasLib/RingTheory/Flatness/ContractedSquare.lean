/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Flatness.Nilpotent

/-!
# Flatness at a Contracted Extended Square

This leaf owns the flatness comparison obtained by contracting the square of
an extended ideal. The contracted ideal is kept as the standard
`Ideal.comap`/`Ideal.map` expression rather than introducing a second ideal
operation for one use case.
-/

@[expose] public section

open scoped TensorProduct

universe u v w

namespace Module.Flat.ContractedSquare

variable {R : Type u} {R' : Type v} [CommRing R] [CommRing R'] [Algebra R R']
variable {M : Type w} [AddCommGroup M] [Module R M]

end Module.Flat.ContractedSquare
