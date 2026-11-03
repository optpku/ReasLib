/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.DifferentialOperator.Basic
public import Mathlib.Algebra.Algebra.Tower

/-!
# Restricting Differential-Operator Order Bounds

This leaf records the two general restriction operations on the recursive
`LinearMap.IsDifferentialOperatorOfOrder` predicate.  They are independent of
principal parts: later representing constructions should consume these lemmas
rather than reproduce their scalar-commutator inductions.
-/

@[expose] public section

universe u v w x y

namespace LinearMap.IsDifferentialOperatorOfOrder

section RestrictScalars

variable {R : Type u} {A : Type v} {S : Type w} {X : Type x} {Y : Type y}
variable [CommSemiring R] [Semiring A] [Semiring S] [Algebra R A]
variable [AddCommGroup X] [Module A X] [Module R X] [IsScalarTower R A X]
variable [Module S X] [SMulCommClass S R X] [SMulCommClass S A X]
variable [AddCommGroup Y] [Module A Y] [Module R Y] [IsScalarTower R A Y]
variable [Module S Y] [SMulCommClass S R Y] [SMulCommClass S A Y]

end RestrictScalars

section RestrictAlgebra

variable {R : Type u} {A : Type v} {S : Type w} {X : Type x} {Y : Type y}
variable [Semiring R] [CommSemiring A] [Semiring S] [Algebra A S]
variable [AddCommGroup X] [Module R X] [Module A X] [Module S X]
variable [SMulCommClass A R X] [SMulCommClass S R X] [IsScalarTower A S X]
variable [AddCommGroup Y] [Module R Y] [Module A Y] [Module S Y]
variable [SMulCommClass A R Y] [SMulCommClass S R Y] [IsScalarTower A S Y]

end RestrictAlgebra

end LinearMap.IsDifferentialOperatorOfOrder
