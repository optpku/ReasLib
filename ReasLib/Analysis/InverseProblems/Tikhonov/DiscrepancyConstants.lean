/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.SpecialFunctions.KernelMoment.Basic
import ReasLib.Analysis.SpecialFunctions.KernelMomentEvaluation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Scalar coefficients for the Tikhonov discrepancy principle

The nonsaturated coefficient uses a ratio of kernel moments and algebraic decay prefactors.
The saturated coefficient uses a kernel-moment sum and the squared adjoint source norm.
-/

public section

noncomputable section

namespace TikhonovDiscrepancy

/-- The nonsaturated Tikhonov discrepancy-principle coefficient `C₁^discrep`,
expressed using the kernel moment `I_{p,2}^{p - q}`. -/
@[expose]
def nonsaturatedConstant (b c p q : ℝ) : ℝ :=
  (((2 * KernelMoment.integral p 2 p + KernelMoment.integral p 2 0) /
      KernelMoment.integral p 2 (p - q)) *
    (c ^ (q / p) / b)) ^ (p / (p + q))

/-- The nonsaturated coefficient is the kernel-moment ratio times
`c ^ (q / p) / b`, raised to the power `p / (p + q)`. -/
theorem nonsaturatedConstant_def (b c p q : ℝ) :
    nonsaturatedConstant b c p q =
      (((2 * KernelMoment.integral p 2 p + KernelMoment.integral p 2 0) /
          KernelMoment.integral p 2 (p - q)) *
        (c ^ (q / p) / b)) ^ (p / (p + q)) := rfl

/-- The saturated Tikhonov discrepancy-principle coefficient `C₂^discrep`,
parameterized by the squared source norm `‖f_true‖_{K*}^2`. -/
@[expose]
def saturatedConstant (c p normKStarSq : ℝ) : ℝ :=
  ((c ^ (1 / p) * (2 * KernelMoment.integral p 2 p + KernelMoment.integral p 2 0)) /
    normKStarSq) ^ (p / (2 * p + 1))

/-- The saturated coefficient is the kernel-moment sum scaled by `c ^ (1 / p)`
and divided by the squared source norm, then raised to the power `p / (2 * p + 1)`. -/
theorem saturatedConstant_def (c p normKStarSq : ℝ) :
    saturatedConstant c p normKStarSq =
      ((c ^ (1 / p) * (2 * KernelMoment.integral p 2 p + KernelMoment.integral p 2 0)) /
        normKStarSq) ^ (p / (2 * p + 1)) := rfl

/-- The nonsaturated discrepancy coefficient is positive for positive `b`
and `c`, exponents `p, q > 1`, and `p - q > -1`. -/
lemma nonsaturatedConstant_pos
    {b c p q : ℝ} (h_b : 0 < b) (h_c : 0 < c) (h_p : 1 < p) (h_q : 1 < q)
    (h_nonsaturated : p - q > -1) :
    0 < nonsaturatedConstant b c p q := by
  have hIntegralMain : 0 < KernelMoment.integral p 2 p := by
    -- The `s = p` moment is integrable because `p > 1`.
    exact KernelMoment.integral_pos (j := 2) (by linarith) (by
      norm_num only [Nat.cast_ofNat]
      linarith)
  have hIntegralZero : 0 < KernelMoment.integral p 2 0 := by
    -- The `s = 0` moment uses the same decay inequality `2 * p - 1 > 0`.
    exact KernelMoment.integral_pos (j := 2) (by norm_num) (by
      norm_num only [Nat.cast_ofNat]
      linarith)
  have hIntegralTail : 0 < KernelMoment.integral p 2 (p - q) := by
    -- The nonsaturated regime supplies the lower-end integrability inequality.
    exact KernelMoment.integral_pos (j := 2) (by linarith) (by
      norm_num only [Nat.cast_ofNat]
      linarith)
  rw [nonsaturatedConstant_def]
  have hMomentSumPos :
      0 < 2 * KernelMoment.integral p 2 p + KernelMoment.integral p 2 0 := by
    nlinarith
  have hBasePos :
      0 <
        ((2 * KernelMoment.integral p 2 p + KernelMoment.integral p 2 0) /
            KernelMoment.integral p 2 (p - q)) *
          (c ^ (q / p) / b) := by
    refine mul_pos ?_ ?_
    · exact div_pos hMomentSumPos hIntegralTail
    · exact div_pos (Real.rpow_pos_of_pos h_c (q / p)) h_b
  -- Positive bases stay positive under the outer real power.
  exact Real.rpow_pos_of_pos hBasePos (p / (p + q))

/-- The saturated discrepancy coefficient is positive for positive `c`,
`p > 1`, and a positive squared adjoint source norm. -/
lemma saturatedConstant_pos
    {c p normKStarSq : ℝ} (h_c : 0 < c) (h_p : 1 < p) (h_normKStarSq_pos : 0 < normKStarSq) :
    0 < saturatedConstant c p normKStarSq := by
  have hIntegralMain : 0 < KernelMoment.integral p 2 p := by
    -- The `s = p` moment is positive exactly as in the nonsaturated constant.
    exact KernelMoment.integral_pos (j := 2) (by linarith) (by
      norm_num only [Nat.cast_ofNat]
      linarith)
  have hIntegralZero : 0 < KernelMoment.integral p 2 0 := by
    -- The zero-order moment contributes the second positive summand.
    exact KernelMoment.integral_pos (j := 2) (by norm_num) (by
      norm_num only [Nat.cast_ofNat]
      linarith)
  rw [saturatedConstant_def]
  have hMomentSumPos :
      0 < 2 * KernelMoment.integral p 2 p + KernelMoment.integral p 2 0 := by
    nlinarith
  have hBasePos :
      0 <
        (c ^ (1 / p) * (2 * KernelMoment.integral p 2 p + KernelMoment.integral p 2 0)) /
          normKStarSq := by
    exact div_pos
      (mul_pos (Real.rpow_pos_of_pos h_c (1 / p)) hMomentSumPos)
      h_normKStarSq_pos
  -- The saturated benchmark is again a positive real power of a positive base.
  exact Real.rpow_pos_of_pos hBasePos (p / (2 * p + 1))

end TikhonovDiscrepancy
