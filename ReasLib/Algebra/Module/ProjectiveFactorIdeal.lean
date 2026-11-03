/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Ideal.Operations
public import ReasLib.LinearAlgebra.LinearMap.Factorisation.Projective

@[expose] public section

/-!
# Projective-factor ideals

For an `R`-module `M`, the scalars whose action on `M` factors through a projective module form
an ideal of `R`.  This ideal is the canonical owner of ideal-projectivity: an ideal `I` makes `M`
ideal-projective precisely when `I` is contained in it.

The ideal-valued API records more information than the original pointwise predicate and makes
monotonicity, comparison, annihilator, and duality results ordinary ideal inclusions.

@stack 0G93
-/

universe u v

namespace Module

variable {R : Type u} [CommSemiring R]
variable {M : Type v} [AddCommMonoid M] [Module R M]

namespace IsIdealProjective

variable {I J : Ideal R}

end IsIdealProjective

namespace projectiveFactorIdeal

end projectiveFactorIdeal

end Module
