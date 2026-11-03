/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Ideal.Maps
public import ReasLib.Algebra.Module.ProjectiveFactorIdeal

@[expose] public section

/-!
# Annihilators and projective-factor ideals

@stack 0G94

Every scalar acting by zero factors through the zero module.  Consequently the annihilator of a
module is contained in its projective-factor ideal.
-/

universe u v

namespace Module

variable {R : Type u} [CommSemiring R]
variable {M : Type v} [AddCommMonoid M] [Module R M]

namespace projectiveFactorIdeal

end projectiveFactorIdeal

namespace IsIdealProjective

end IsIdealProjective

end Module
