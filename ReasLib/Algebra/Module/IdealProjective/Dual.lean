/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.ProjectiveFactorIdeal
public import ReasLib.LinearAlgebra.LinearMap.Factorisation.Dual

@[expose] public section

/-!
# Duals and projective-factor ideals

@stack 0G96

For a finite module, dualization carries each projective factorisation of a scalar endomorphism
to one on the dual.  The natural statement is an inclusion of projective-factor ideals.
-/

universe u v

namespace Module

variable {R : Type u} [CommSemiring R]
variable {M : Type v} [AddCommMonoid M] [Module R M] [Module.Finite R M]

namespace projectiveFactorIdeal

end projectiveFactorIdeal

namespace IsIdealProjective

end IsIdealProjective

end Module
