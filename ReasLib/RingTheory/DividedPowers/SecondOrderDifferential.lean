/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DividedPowers.BilinearExtension
public import ReasLib.RingTheory.DividedPowers.TrivSqZeroExt
public import Mathlib.Algebra.Category.Ring.Basic

/-!
# Two-direction bilinear extensions

A bilinear pairing gives an extension with two independent module coordinates and a
second-order coordinate. The two coordinate inclusions from a square-zero extension
preserve its full coordinate divided-power ideal.
-/

@[expose] public section

noncomputable section

universe u v w

namespace DividedPowers.SecondOrderDifferential

variable {A : Type u} {M : Type v} {N : Type w}
variable [CommRing A] [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
variable (w : M →ₗ[A] M →ₗ[A] N)

variable [Module Aᵐᵒᵖ M] [IsCentralScalar A M]

end DividedPowers.SecondOrderDifferential
