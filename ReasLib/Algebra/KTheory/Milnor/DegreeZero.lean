/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.KTheory.Milnor.Basic
public import Mathlib.Algebra.Group.Equiv.Basic
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel

/-!
# The augmentation for degree-zero Milnor K-theory

The tensor algebra over ℤ on the additive form of a field's unit group admits
an augmentation to ℤ. It fixes the degree-zero scalars and sends the degree-one
generators, hence all positive-degree tensors, to zero. This module defines
that augmentation on the tensor algebra used to construct the Milnor K-ring.
-/

@[expose] public section

noncomputable section

universe u

namespace MilnorK

/-- The tensor-algebra augmentation sends every positive-degree generator to zero. -/
private def tensorAugmentation (F : Type u) [Field F] :
    TensorAlgebra ℤ (Additive Fˣ) →+* ℤ :=
  (TensorAlgebra.lift ℤ (0 : Additive Fˣ →ₗ[ℤ] ℤ)).toRingHom

end MilnorK
