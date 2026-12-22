/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Data.Fin.Lift
public import Mathlib.LinearAlgebra.TensorPower.Symmetric

@[expose] public section

open scoped TensorProduct

/-!
# Left tensor maps for finite symmetric tensor powers

This file provides the finite-index comparison map which prepends a factor to a symmetric
tensor power. Its public source and target use `Fin.Lift`, the universe-adjusted
finite indexing type required by mathlib's symmetric tensor power construction.
-/

namespace SymmetricPower

universe u v w

section

variable {R : Type u} [CommSemiring R]
variable {M₂ : Type v} [AddCommMonoid M₂] [Module R M₂]
variable {M₁ : Type w} [AddCommMonoid M₁] [Module R M₁]

/-- Prepends a factor to a family indexed by `Fin.Lift n`. -/
def cons (x : M₁) (m : Fin.Lift n → M₁) : Fin.Lift (n + 1) → M₁
  | ⟨i⟩ => Fin.cases x (fun j ↦ m ⟨j⟩) i

namespace Internal

end Internal

end

end SymmetricPower
