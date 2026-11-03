/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.GradedMulAction
public import Mathlib.Algebra.Module.Submodule.Map
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Graded scalar actions along linear maps

This leaf contains the map and preimage constructions for internally graded scalar actions.
They are independent of quotients; quotient-specific grading families import this support and
specialize it to their canonical quotient maps.
-/

@[expose] public section

universe uA uB uR uM uQ uS

namespace Submodule

variable {ιA : Type uA} {ιB : Type uB} [VAdd ιA ιB]
variable {R : Type uR} [Semiring R]
variable {A : Type uS} {S : Type*} [SetLike S A]
variable {M : Type uM} [AddCommMonoid M] [Module R M]
variable {Q : Type uQ} [AddCommMonoid Q] [Module R Q]
variable [SMul A M] [SMul A Q]

end Submodule
