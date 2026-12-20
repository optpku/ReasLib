/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Yijie Wang, Yuhao Jiang, Zaiwen Wen, Siyuan Shao, Yunxi Duan
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.EReal.Inv

/-!
# Positive scaling of extended reals

Multiplication by a positive real scalar is an order isomorphism of the extended
real line, with inverse given by multiplication by the reciprocal. The inverse
laws hold at both infinities. The module also rewrites an upper bound of one on
a positively scaled nonnegative value as an upper bound by the reciprocal.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Sections 13–15.
-/

@[expose] public section

/-- Multiplication by a positive real number is an order isomorphism on all of `EReal`, with inverse given by multiplication by its reciprocal. -/
noncomputable def EReal.mulPosOrderIso (t : ℝ) (ht : 0 < t) : EReal ≃o EReal where
  toFun x := (t : EReal) * x
  invFun x := ((t⁻¹ : ℝ) : EReal) * x
  left_inv x := by
    have htne : t ≠ 0 := ne_of_gt ht
    -- `t⁻¹ * (t * x) = (t⁻¹ * t) * x = x`.
    calc
      ((t⁻¹ : ℝ) : EReal) * ((t : EReal) * x) = (((t⁻¹ : ℝ) : EReal) * (t : EReal)) * x := by
        simp [mul_assoc]
      _ = ((t⁻¹ * t : ℝ) : EReal) * x := by
        -- `↑(t⁻¹ * t) = ↑t⁻¹ * ↑t`.
        simp [mul_assoc]
      _ = (1 : EReal) * x := by
        -- Now use `t⁻¹ * t = 1` in `ℝ`.
        simp [inv_mul_cancel₀ (a := t) htne]
      _ = x := by simp
  right_inv x := by
    have htne : t ≠ 0 := ne_of_gt ht
    -- `(t * (t⁻¹ * x)) = (t * t⁻¹) * x = x`.
    calc
      (t : EReal) * (((t⁻¹ : ℝ) : EReal) * x) = ((t : EReal) * ((t⁻¹ : ℝ) : EReal)) * x := by
        simp [mul_assoc]
      _ = ((t * t⁻¹ : ℝ) : EReal) * x := by
        -- `↑(t * t⁻¹) = ↑t * ↑t⁻¹`.
        simp [mul_assoc]
      _ = (1 : EReal) * x := by
        simp [mul_inv_cancel₀ (a := t) htne]
      _ = x := by simp
  map_rel_iff' := by
    intro a b
    constructor
    · intro hab
      have ht_inv_nonneg : (0 : EReal) ≤ ((t⁻¹ : ℝ) : EReal) := by
        have : (0 : ℝ) ≤ t⁻¹ := le_of_lt (inv_pos_of_pos ht)
        exact_mod_cast this
      have hab' := mul_le_mul_of_nonneg_left hab ht_inv_nonneg
      have htne : t ≠ 0 := ne_of_gt ht
      -- Cancel the positive scalar on the left.
      have hab'' :
          (((t⁻¹ : ℝ) : EReal) * (t : EReal)) * a ≤ (((t⁻¹ : ℝ) : EReal) * (t : EReal)) * b := by
        simpa [mul_assoc] using hab'
      have hcoeff : ((t⁻¹ : ℝ) : EReal) * (t : EReal) = (1 : EReal) := by
        -- `↑(t⁻¹ * t) = ↑t⁻¹ * ↑t` and `t⁻¹ * t = 1` in `ℝ`.
        calc
          ((t⁻¹ : ℝ) : EReal) * (t : EReal) = ((t⁻¹ * t : ℝ) : EReal) := by
            simp
          _ = (1 : EReal) := by simp [inv_mul_cancel₀ (a := t) htne]
      simpa [hcoeff] using hab''
    · intro hab
      have ht_nonneg : (0 : EReal) ≤ (t : EReal) := by
        have : (0 : ℝ) ≤ t := le_of_lt ht
        exact_mod_cast this
      exact mul_le_mul_of_nonneg_left hab ht_nonneg

/-- The forward map of the positive-scaling order isomorphism multiplies by the given scalar. -/
@[simp] theorem EReal.mulPosOrderIso_apply (t : ℝ) (ht : 0 < t) (x : EReal) :
    mulPosOrderIso t ht x = (t : EReal) * x :=
  rfl

/-- Multiplication by a positive real scalar cancels multiplication by its reciprocal
on every extended real. -/
theorem EReal.coe_mul_coe_inv_mul_cancel_of_pos {a : ℝ} (ha : 0 < a) (z : EReal) :
    (a : EReal) * (((a⁻¹ : ℝ) : EReal) * z) = z :=
  (mulPosOrderIso a ha).apply_symm_apply z

/-- Multiplication by the reciprocal of a positive real scalar cancels multiplication
by the original scalar on every extended real. -/
theorem EReal.coe_inv_mul_coe_mul_cancel_of_pos {a : ℝ} (ha : 0 < a) (z : EReal) :
    ((a⁻¹ : ℝ) : EReal) * ((a : EReal) * z) = z :=
  (mulPosOrderIso a ha).symm_apply_apply z

/-- Multiplying a nonnegative extended real by a positive real `t` gives a value
at most one exactly when the extended real is at most the reciprocal of `t`. -/
lemma mul_le_one_iff_le_inv_pos {t : ℝ} {a : EReal} (ht : 0 < t) (ha : 0 ≤ a) :
    (t : EReal) * a ≤ (1 : EReal) ↔ a ≤ (t⁻¹ : EReal) := by
  clear ha
  have h := (EReal.mulPosOrderIso t ht).le_iff_le
    (x := a) (y := ((t⁻¹ : ℝ) : EReal))
  have hcancel : (t : EReal) * ((t⁻¹ : ℝ) : EReal) = 1 := by
    rw [← EReal.coe_mul, mul_inv_cancel₀ (ne_of_gt ht), EReal.coe_one]
  rw [← EReal.coe_inv]
  simpa only [EReal.mulPosOrderIso_apply, hcancel] using h
