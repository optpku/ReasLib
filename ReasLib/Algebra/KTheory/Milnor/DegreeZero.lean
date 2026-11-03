/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.KTheory.Milnor.Basic
public import Mathlib.Algebra.Group.Equiv.Basic
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel

@[expose] public section

noncomputable section

universe u

namespace MilnorK

/-- The tensor-algebra augmentation sends every positive-degree generator to zero. -/
private def tensorAugmentation (F : Type u) [Field F] :
    TensorAlgebra ℤ (Additive Fˣ) →+* ℤ :=
  (TensorAlgebra.lift ℤ (0 : Additive Fˣ →ₗ[ℤ] ℤ)).toRingHom

end MilnorK
