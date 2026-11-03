/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.Tactic.CrossRefAttribute

/-!
# A tensor right-exactness criterion for bijectivity

This leaf packages the elementary consequence of tensor right exactness used
when the left map of an exact pair vanishes after tensoring.
-/

@[expose] public section

universe u v w x y

namespace TensorProduct.RightExact

variable {R : Type u} [CommRing R]
variable {Q : Type v} [AddCommGroup Q] [Module R Q]
variable {M : Type w} {N : Type x} {P : Type y}
variable [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
variable [Module R M] [Module R N] [Module R P]

end TensorProduct.RightExact
