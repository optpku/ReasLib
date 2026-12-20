/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Group.Real

import Mathlib.Algebra.GroupWithZero.Action.Units

/-!
# Recovering residuals after division by a scalar

A vector or real residual that vanishes whenever its scalar denominator vanishes
can be recovered by multiplying its quotient by that denominator, with quotient
defined to be zero at zero. For a nonzero denominator, a norm bound proportional
to its absolute value gives a uniform bound on the scaled vector.
-/

public section

/-- A vector residual that vanishes when its real denominator is zero equals that
denominator acting on the inverse-scaled residual, with the quotient set to zero
at a zero denominator. -/
theorem eq_smul_ite_inv_smul_of_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : ℝ) (v : E) (hzero : d = 0 → v = 0) :
    v = d • (if d = 0 then 0 else d⁻¹ • v) := by
  by_cases hd : d = 0
  · simp [hd, hzero hd]
  · simpa only [hd, ite_false] using (smul_inv_smul₀ hd v).symm

/-- A real residual that vanishes when its denominator is zero equals the
denominator times the quotient, with the quotient set to zero at a zero
denominator. -/
theorem Real.eq_mul_ite_div_of_eq_zero
    (d v : ℝ) (hzero : d = 0 → v = 0) :
    v = d * (if d = 0 then 0 else v / d) := by
  by_cases hd : d = 0
  · simp [hd, hzero hd]
  · simpa only [hd, ite_false] using (mul_div_cancel₀ v hd).symm

/-- If the norm of a vector residual is bounded by `C * |d|` for a nonzero real
denominator `d`, the residual scaled by `d⁻¹` has norm at most `C`. -/
theorem norm_inv_smul_le_of_norm_le_mul_abs
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : ℝ) (v : E) (C : ℝ)
    (hbound : ‖v‖ ≤ C * |d|) (hd : d ≠ 0) :
    ‖d⁻¹ • v‖ ≤ C := by
  rw [norm_smul, Real.norm_eq_abs, abs_inv, ← div_eq_inv_mul]
  exact (div_le_iff₀ (abs_pos.mpr hd)).mpr hbound
