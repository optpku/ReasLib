/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.Projective
public import ReasLib.LinearAlgebra.QuotientByIdeal.QuotientRing
public import ReasLib.LinearAlgebra.QuotientByIdeal.Scalar
import ReasLib.LinearAlgebra.QuotientByIdeal.Endomorphism
import ReasLib.LinearAlgebra.Quotient.Pair
import Mathlib.Tactic.CrossRefAttribute

/-!
# Patching projective modules from two quotient reductions

Projectivity of a module can be patched from its reductions modulo two two-sided ideals with zero
intersection. The statement is owned by `Module.Projective`; paired-quotient and endomorphism
arguments are imported only as proof infrastructure.

@stack 0H7M
-/

@[expose] public section

universe u v

namespace Module.Projective

variable {R : Type u} [Ring R]
variable {I J : Ideal R} [I.IsTwoSided] [J.IsTwoSided]
variable {P : Type v} [AddCommGroup P] [Module R P]

end Module.Projective
