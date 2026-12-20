/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Order.Group.PosPart
public import Mathlib.Basic.Sign.Defs
public import Mathlib.Algebra.Order.Ring.Basic
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Tactic.Abel
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Basic.Real.Sign
public import Mathlib.Tactic.Positivity

/-!
# Scalar and coordinatewise soft thresholding

Soft thresholding multiplies the input sign by the positive part of
`|y| - λ`. For a nonnegative threshold it vanishes on `[-λ, λ]` and
moves every input outside that interval toward zero by `λ`. The module
also defines the coordinatewise operation on a finite product and relates
the real output magnitude to the input sign.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 6.
-/

@[expose] public section

noncomputable section

open SignType

section

variable {α : Type*} [Ring α] [LinearOrder α]

/-- The soft thresholding function with parameter `λ` is the map
`y ↦ (|y| - λ)⁺ * sign y`. -/
def soft_thresholding (lam : α) : α → α :=
  fun y ↦ (|y| - lam)⁺ * sign y

/-- Evaluating the soft-thresholding operator gives its defining positive-part/sign formula. -/
@[simp] theorem soft_thresholding_apply (lam y : α) :
    soft_thresholding lam y = (|y| - lam)⁺ * sign y := rfl

end

section

variable {ι : Type*} {α : Type*} [Ring α] [LinearOrder α]

/-- Soft thresholding on a coordinate product applies scalar soft thresholding to each
coordinate. -/
def softThreshold (lam : α) : PiLp 2 (fun _ : ι => α) → PiLp 2 (fun _ : ι => α) :=
  WithLp.map 2 (Pi.map (fun _ => soft_thresholding lam))

/-- Each coordinate of soft thresholding is the scalar soft thresholding of that coordinate. -/
@[simp] theorem softThreshold_apply (lam : α) (x : PiLp 2 (fun _ : ι => α)) (i : ι) :
    softThreshold lam x i = soft_thresholding lam (x i) := rfl

end

section

variable {α : Type*} [Ring α] [LinearOrder α] [IsStrictOrderedRing α]

/-- For a nonnegative threshold, soft thresholding has the usual three-branch piecewise
presentation. -/
theorem soft_thresholding_eq_piecewise {lam : α} (hlam : 0 ≤ lam) (y : α) :
    soft_thresholding lam y =
      if lam ≤ y then y - lam else if |y| < lam then 0 else y + lam := by
  by_cases hly : lam ≤ y
  · have hy : 0 ≤ y := le_trans hlam hly
    by_cases hy0 : y = 0
    · have hlam0 : lam = 0 := le_antisymm (hy0 ▸ hly) hlam
      simp [soft_thresholding, hy0, hlam0]
    · have hyne : 0 ≠ y := by
        intro h0
        exact hy0 h0.symm
      have hypos : 0 < y := lt_of_le_of_ne hy hyne
      simp [soft_thresholding, hly, abs_of_nonneg hy, sign_pos hypos]
  · by_cases habs : |y| < lam
    · simp [soft_thresholding, hly, habs, posPart_of_nonpos (sub_nonpos.mpr habs.le)]
    · have hlamabs : lam ≤ |y| := le_of_not_gt habs
      have hyneg : y < 0 := by
        by_contra hy_nonneg
        exact hly (by simpa [abs_of_nonneg (le_of_not_gt hy_nonneg)] using hlamabs)
      have hyabs : |y| = -y := abs_of_neg hyneg
      have hneg : lam ≤ -y := by simpa [hyabs] using hlamabs
      calc
        soft_thresholding lam y = (-y - lam) * (-1 : α) := by
          simp [soft_thresholding, hyabs, sign_neg hyneg,
            posPart_of_nonneg (sub_nonneg.mpr hneg)]
        _ = -(-y - lam) := by simp
        _ = y + lam := by abel_nf
        _ = if lam ≤ y then y - lam else if |y| < lam then 0 else y + lam := by
          simp [hly, habs]

end

/-- The real coercion of `SignType.sign` agrees with `Real.sign`. -/
private theorem signType_sign_coe_eq_real_sign (t : ℝ) :
    (((SignType.sign t : SignType) : ℝ)) = Real.sign t := by
  -- Compare the three scalar sign regimes directly.
  obtain hneg | rfl | hpos := lt_trichotomy t 0
  · rw [_root_.sign_neg hneg, SignType.coe_neg_one, Real.sign_of_neg hneg]
  · simp [Real.sign_zero]
  · rw [_root_.sign_pos hpos, SignType.coe_one, Real.sign_of_pos hpos]

/-- For a nonnegative threshold `μ`, the magnitude of real soft thresholding is the
positive-part radius `max (|t| - μ) 0`. -/
theorem Real.abs_soft_thresholding
    (μ : NNReal) (t : ℝ) :
    |soft_thresholding (μ : ℝ) t| = max (|t| - (μ : ℝ)) 0 := by
  by_cases ht : t = 0
  · -- At the origin the thresholded value is zero, so its magnitude vanishes.
    simp [ht, soft_thresholding_apply]
  · -- Away from the origin, the sign factor contributes absolute value one.
    have hsign : |(((SignType.sign t : SignType) : ℝ))| = 1 := by
      obtain hneg | hpos := lt_or_gt_of_ne ht
      · rw [signType_sign_coe_eq_real_sign]
        simp [Real.sign_of_neg hneg]
      · rw [signType_sign_coe_eq_real_sign]
        simp [Real.sign_of_pos hpos]
    calc
      |soft_thresholding (μ : ℝ) t| = |(|t| - (μ : ℝ))⁺ * (((SignType.sign t : SignType) : ℝ))| := by
        simp [soft_thresholding_apply]
      _ = |(|t| - (μ : ℝ))⁺| * |(((SignType.sign t : SignType) : ℝ))| := by
        rw [abs_mul]
      _ = (|t| - (μ : ℝ))⁺ := by
        rw [hsign, mul_one, abs_of_nonneg (by positivity)]
      _ = max (|t| - (μ : ℝ)) 0 := rfl

/-- For a nonnegative threshold, multiplying the soft-threshold magnitude by the input
real sign recovers the soft-thresholded value. -/
theorem Real.abs_soft_thresholding_mul_sign
    (μ : NNReal) (t : ℝ) :
    |soft_thresholding (μ : ℝ) t| * Real.sign t = soft_thresholding (μ : ℝ) t := by
  -- Rewrite both sides to the same positive-part times sign expression.
  rw [show (Real.sign t : ℝ) = (((SignType.sign t : SignType) : ℝ)) by
    rw [signType_sign_coe_eq_real_sign]]
  rw [Real.abs_soft_thresholding]
  rw [soft_thresholding_apply]
  rfl

end
