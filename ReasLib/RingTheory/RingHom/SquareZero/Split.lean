/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import ReasLib.RingTheory.RingHom.SquareZero.Solution

/-!
# Split square-zero extensions

This file records the canonical split square-zero extension and the associated
identity-diagram solution used as a basepoint for extension classes.
-/

@[expose] public section

noncomputable section

universe u

open TrivSqZeroExt

namespace RingHom.SquareZeroExtension

/-- The opposite scalar action induced by a commutative ring action. -/
@[reducible] def moduleMulOpposite (R M : Type u) [CommRing R] [AddCommGroup M]
    [Module R M] : Module Rᵐᵒᵖ M :=
  Module.compHom M ((RingHom.id R).fromOpposite fun x y ↦ mul_comm x y)

variable (A B N : Type u) [CommRing A] [CommRing B] [Algebra A B]
variable [AddCommGroup N] [Module B N] [Module A N] [IsScalarTower A B N]

end SquareZeroExtension

end RingHom
