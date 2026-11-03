/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.DifferentialOperator.Basic
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Differential Operators Checked on Algebra Generators

This leaf isolates the subalgebra argument which promotes commutator bounds
from a generating family to all scalars.  It does not use principal parts.

@stack 0G35
-/

@[expose] public section

universe u v w x y

namespace LinearMap.IsDifferentialOperatorOfOrder

section Generators

variable {R : Type u} {S : Type v} {ι : Type w} {M : Type x} {N : Type y}
variable [CommSemiring R] [CommSemiring S] [Algebra R S]
variable [AddCommGroup M] [AddCommGroup N]
variable [Module S M] [Module S N] [Module R M] [Module R N]
variable [IsScalarTower R S M] [IsScalarTower R S N]

end Generators

end LinearMap.IsDifferentialOperatorOfOrder
