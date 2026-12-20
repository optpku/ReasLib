/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp

/-!
# Derivative and gradient of the Hilbert space norm

At a nonzero point `x` in a real Hilbert space, the Fréchet derivative of the norm
pairs a direction with the unit vector `‖x‖⁻¹ • x`. That unit vector is the gradient
of the norm at `x`. The derivative formula follows by taking the square root of
the squared norm near `x`.
-/

public section

open InnerProductSpace
open scoped Gradient

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- At a nonzero point `x` in a real Hilbert space, the Fréchet derivative of the norm is the
continuous linear functional represented by the normalized vector `‖x‖⁻¹ • x`. -/
theorem hasFDerivAt_norm_of_ne_zero {x : H} (hx : x ≠ 0) :
    HasFDerivAt (fun y : H ↦ ‖y‖) (toDual ℝ H (‖x‖⁻¹ • x)) x := by
  have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hsq_ne : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero _ hnorm
  have hsq : HasFDerivAt (fun y : H ↦ ‖y‖ ^ 2) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hcomp := hsq.sqrt hsq_ne
  simp only [Real.sqrt_sq (norm_nonneg _)] at hcomp
  convert hcomp using 1
  ext y
  simp only [toDual_apply_apply, real_inner_smul_left, smul_apply, innerSL_apply_apply, smul_eq_mul]
  field_simp [hnorm]
  rw [two_smul, mul_two]

/-- On a real Hilbert space, the norm has gradient `‖x‖⁻¹ • x` at each nonzero point `x`. -/
theorem hasGradientAt_norm_of_ne_zero {x : H} (hx : x ≠ 0) :
    HasGradientAt (fun y : H ↦ ‖y‖) (‖x‖⁻¹ • x) x :=
  hasGradientAt_iff_hasFDerivAt.mpr (hasFDerivAt_norm_of_ne_zero hx)

/-- The gradient of the norm at a nonzero point `x` of a real Hilbert space is the normalized
vector `‖x‖⁻¹ • x`. -/
theorem gradient_norm_of_ne_zero {x : H} (hx : x ≠ 0) :
    ∇ (fun y : H ↦ ‖y‖) x = ‖x‖⁻¹ • x :=
  (hasGradientAt_norm_of_ne_zero hx).gradient
