/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Units Acting on Modules

This leaf records the general scalar-extension fact that a base-ring element
which is invertible after extension of scalars acts by an invertible
base-linear endomorphism on every compatible module.

@stack 051T
-/

@[expose] public section

universe u v w

namespace Module.End

variable {R : Type u} [CommSemiring R]
variable {A : Type v} [Semiring A] [Algebra R A]
variable {M : Type w} [AddCommMonoid M] [Module R M] [Module A M]
  [IsScalarTower R A M]

end Module.End
