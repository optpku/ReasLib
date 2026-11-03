/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.DifferentialOperator.Basic
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Finite-Order Differential Endomorphisms

This leaf packages the endomorphisms of a module that have some finite
differential-operator order into their natural subring.  The construction only
depends on the commuting scalar action used by the order predicate; algebra
towers enter later, only for scalar-extension applications.

@stack 0H95
-/

@[expose] public section

universe u v w

namespace DifferentialOperator

section FiniteOrderEndomorphisms

variable {R : Type u} {S : Type v} {M : Type w}
variable [Semiring R] [AddCommGroup M] [Module R M]
variable [DistribSMul S M] [SMulCommClass S R M]

end FiniteOrderEndomorphisms

namespace FiniteOrderEndomorphisms

section ScalarAction

variable {R : Type u} {S : Type v} {M : Type w}
variable [Semiring R] [Semiring S] [AddCommGroup M]
variable [Module R M] [Module S M]
variable [SMulCommClass S R M] [SMulCommClass S S M]

end ScalarAction

end FiniteOrderEndomorphisms

end DifferentialOperator
