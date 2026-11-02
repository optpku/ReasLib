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
