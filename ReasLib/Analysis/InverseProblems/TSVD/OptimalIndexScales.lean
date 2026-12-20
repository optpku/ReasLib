/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang, ReasBook Team
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InverseProblems.TSVD.Benchmark
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scaling laws for optimal TSVD indices

This file evaluates the noise weight and the leading scalar error at the optimal TSVD index profile.
-/

public section

namespace TsvdEstimation

/-- For positive `b, c, σ, n` and `0 < p + q`, the weight
`b / (optimalIndexProfile b c p q σ n) ^ (p + q)` equals `σ ^ 2 / (n * c)`. -/
theorem optimalIndexProfile_noiseScale {b c p q σ : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hpq : 0 < p + q) (hσ : 0 < σ)
    {n : ℕ} (hn : 0 < n) :
    b / (optimalIndexProfile b c p q σ n) ^ (p + q) = σ ^ 2 / ((n : ℝ) * c) := by
  have hX : 0 < σ ^ 2 / (n : ℝ) := by positivity
  rw [optimalIndexProfile_def, Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul (mul_pos hb hc).le, ← Real.rpow_mul hX.le,
    show (1 / (p + q)) * (p + q) = 1 by field_simp,
    show -(1 / (p + q)) * (p + q) = -1 by field_simp,
    Real.rpow_one, Real.rpow_neg_one]
  field_simp

/-- For positive `b, c, σ, n` and `p, q > 1`, the leading scalar bias and variance
evaluated at the optimal index profile sum to the optimal error constant times
`(σ ^ 2 / n) ^ ((q - 1) / (p + q))`. -/
theorem optimalIndexProfile_errorScale {b c p q σ : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hp : 1 < p) (hq : 1 < q) (hσ : 0 < σ)
    {n : ℕ} (hn : 0 < n) :
    b * (1 / (q - 1) + 1 / (p + 1)) * (optimalIndexProfile b c p q σ n) ^ (1 - q) =
      optimalErrorConstant b c p q * (σ ^ 2 / (n : ℝ)) ^ ((q - 1) / (p + q)) := by
  have hpq : p + q ≠ 0 := by linarith
  have hX : 0 < σ ^ 2 / (n : ℝ) := by positivity
  have hpow : (optimalIndexProfile b c p q σ n) ^ (1 - q) =
      b ^ ((1 - q) / (p + q)) * c ^ ((1 - q) / (p + q)) *
        (σ ^ 2 / (n : ℝ)) ^ ((q - 1) / (p + q)) := by
    rw [optimalIndexProfile_def, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (mul_pos hb hc).le, ← Real.rpow_mul hX.le,
      show (1 / (p + q)) * (1 - q) = (1 - q) / (p + q) by ring,
      show -(1 / (p + q)) * (1 - q) = (q - 1) / (p + q) by ring,
      Real.mul_rpow hb.le hc.le]
  have hcPow : (c ^ (q - 1)) ^ (1 / (p + q)) = (c ^ ((1 - q) / (p + q)))⁻¹ := by
    rw [← Real.rpow_mul hc.le, ← Real.rpow_neg hc.le]
    congr 1
    ring
  have hbPow : b * b ^ ((1 - q) / (p + q)) = (b ^ (p + 1)) ^ (1 / (p + q)) := by
    calc
      _ = b ^ (1 + (1 - q) / (p + q)) := by rw [Real.rpow_add hb, Real.rpow_one]
      _ = _ := by
        rw [← Real.rpow_mul hb.le]
        congr 1
        field_simp
        ring
  have hconstant : (b ^ (p + 1) / c ^ (q - 1)) ^ (1 / (p + q)) =
      (b * b ^ ((1 - q) / (p + q))) * c ^ ((1 - q) / (p + q)) := by
    rw [Real.div_rpow (by positivity) (by positivity), hcPow, div_inv_eq_mul, ← hbPow]
  rw [hpow, optimalErrorConstant_def, hconstant]
  have hcoef : 1 / (q - 1) + 1 / (p + 1) = (p + q) / ((p + 1) * (q - 1)) := by
    field_simp [show q - 1 ≠ 0 by linarith, show p + 1 ≠ 0 by linarith]
    ring
  rw [hcoef]
  ring

end TsvdEstimation
