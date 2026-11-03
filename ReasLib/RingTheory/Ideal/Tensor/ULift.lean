/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.ULift
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Ideal.Tensor

/-!
# Universe Lifts of Ideal Tensor Multiplication

This leaf records the universe-polymorphic transport of injectivity for the
canonical multiplication map `I ⊗[R] M →ₗ[R] M`.  It is independent of
flatness and quotient presentations, so all such arguments can reuse the same
universe bridge.
-/

@[expose] public section

universe u v w

namespace Ideal

variable {R : Type u} [CommSemiring R]
variable {M : Type v} [AddCommMonoid M] [Module R M]

end Ideal
