/-
Copyright (c) 2023 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Ziyu Wang, Zaiwen Wen
-/
module

public import ReasLib.Analysis.Calculus.Gradient.SMul
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Gradients of translated quadratic functions -/
public section
noncomputable section
open InnerProductSpace

/-- A scaled squared distance has the expected gradient in a real Hilbert space. -/
theorem hasGradientAt_const_mul_norm_sub_sq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (c : ℝ) (a x : E) :
    HasGradientAt (fun y ↦ c * ‖y - a‖ ^ 2) ((2 * c) • (x - a)) x := by
  have hsq : HasGradientAt (fun y : E ↦ ‖y - a‖ ^ 2) ((2 : ℝ) • (x - a)) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert! (hasStrictFDerivAt_norm_sq (x - a)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).sub_const a) using 1
    ext y
    simp [InnerProductSpace.toDual_apply_apply, real_inner_smul_left, two_mul]
  simpa [smul_smul, mul_comm] using hsq.const_mul c

@[expose] public section

open scoped Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The half squared norm `x ↦ ‖x‖² / 2` has gradient witness `x` at every point of a complete
real inner product space. -/
theorem hasGradientAt_half_squared_norm_div_two (x : E) :
    HasGradientAt (fun y : E ↦ ‖y‖ ^ 2 / 2) x x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  convert! (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_smul (1 / 2 : ℝ) using 1
  · ext y
    simp [Pi.smul_apply, div_eq_mul_inv, mul_comm]
  · ext y
    simp [InnerProductSpace.toDual_apply_apply]

/-- The gradient of the half squared norm on a complete real inner product space is the identity.
-/
@[simp] theorem gradient_half_squared_norm_div_two (x : E) :
    ∇ (fun y : E ↦ ‖y‖ ^ 2 / 2) x = x :=
  (hasGradientAt_half_squared_norm_div_two x).gradient

/-- The negative half squared norm has gradient `-x` at every point of a complete real inner
product space. -/
theorem hasGradientAt_negative_half_norm_sq (x : E) :
    HasGradientAt (fun y : E ↦ -(‖y‖ ^ 2 / 2)) (-x) x := by
  simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc, smul_eq_mul] using
    (hasGradientAt_const_mul_norm_sub_sq (E := E) (-(1 / 2 : ℝ)) 0 x)

/-- The gradient of the negative half squared norm is the negation map. -/
@[simp] theorem gradient_negative_half_norm_sq (x : E) :
    ∇ (fun y : E ↦ -(‖y‖ ^ 2 / 2)) x = -x :=
  (hasGradientAt_negative_half_norm_sq x).gradient
