/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import ReasLib.LinearAlgebra.LinearMap.Factorisation.FiniteProjective

@[expose] public section

/-!
# Duals of finite-projective factorisations

@stack 0G96
-/

universe u v w

namespace LinearMap

variable {R : Type u} [CommSemiring R]
variable {M : Type v} [AddCommMonoid M] [Module R M]
variable {N : Type w} [AddCommMonoid N] [Module R N]
variable {f : M →ₗ[R] N}

namespace Factorisation.FiniteProjective

end Factorisation.FiniteProjective

end LinearMap
