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
# Functoriality of symmetric tensor powers

This file supplies the map induced on an arbitrary-index symmetric tensor power by a
linear map of modules. The construction belongs at the semiring level and does not require the
index type to be finite.
-/

namespace SymmetricPower

universe u v w x

section

variable {R : Type u} [CommSemiring R]
variable {M₁ : Type v} [AddCommMonoid M₁] [Module R M₁]
variable {M : Type w} [AddCommMonoid M] [Module R M]
variable {M₂ : Type x} [AddCommMonoid M₂] [Module R M₂]
variable {ι : Type u}

namespace Internal

end Internal

end

end SymmetricPower
