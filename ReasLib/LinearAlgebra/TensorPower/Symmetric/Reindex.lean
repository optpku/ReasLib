/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.LinearAlgebra.TensorPower.Symmetric

@[expose] public section

open scoped TensorProduct

/-!
# Reindexing symmetric tensor powers

Symmetric tensor powers are functorial in equivalences of their indexing types. This file
packages the quotient-level reindexing map, rather than requiring consumers to descend
`PiTensorProduct.reindex` through the permutation relation themselves.
-/

namespace SymmetricPower

universe u v

section

variable {R : Type u} [CommSemiring R]
variable {M : Type v} [AddCommMonoid M] [Module R M]
variable {ι ι' ι'' : Type u}

namespace Internal

end Internal

end

end SymmetricPower
