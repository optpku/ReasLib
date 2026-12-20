/-
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, Terence Tao, sendov
ReasBook module-path adaptation: Chengliang Tan.
-/

module

public import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.Bounds
import ReasLib.Analysis.SpecialFunctions.QuadraticIntegrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Set

/-!
# Endpoint substitution for the classical Sendov reduction

An upper bound on the quadratic at one controls the rational terms in the classical
inequality and its weighted interval integral, giving the numerical bound `R`.
-/

public section

namespace Sendov.Classical

open MeasureTheory

variable {n : ℕ} {a x α : ℝ}

/-- For `5 ≤ n`, `x ^ 2 ≤ 1`, and positive `α = M n * (1 - a ^ 2) / 2`, the endpoint
bound `β(1) ≤ α / (3 + α)` bounds the displayed rational terms and cubic-weighted moment
by `R n α`. If their sum is at least one, then `1 ≤ R n α`. -/
theorem stat_of_one_le (hn : 5 ≤ n) (hx : x ^ 2 ≤ 1)
    (hα : α = M n * (1 - a ^ 2) / 2) (hα0 : 0 < α)
    (hbeta : Real.normalizedQuadratic (a * x) (a ^ 2) 1 ≤ α / (3 + α))
    (h1le : 1 ≤ Real.normalizedQuadratic (a * x) (a ^ 2) 1 /
        (2 * α * (1 - Real.normalizedQuadratic (a * x) (a ^ 2) 1))
      + Real.normalizedQuadratic (a * x) (a ^ 2) 1 / (4 * α)
      + 1 / (2 * M n)
      + Real.normalizedQuadratic (a * x) (a ^ 2) 1 / (4 * α * M n)
      + (a ^ 2) ^ 2 * n * M n * ((n : ℝ) - 2) *
          Real.normalizedQuadratic (a * x) (a ^ 2) 1 / (4 * α)
        * ∫ t in (0 : ℝ)..1, t ^ 3 *
            Real.normalizedQuadratic (a * x) (a ^ 2) t ^ (((n : ℝ) - 4) / 2)) :
    1 ≤ R n α := by
  have hn2 : 2 ≤ n := by omega
  have hnR : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hM : 0 < M n := M_pos hn2
  have h3 : (0 : ℝ) < 3 + α := three_add_pos hα0.le
  have hA : A n α = a ^ 2 := A_eq_sq hn2 hα
  set B1 : ℝ := Real.normalizedQuadratic (a * x) (a ^ 2) 1
  -- The endpoint bound makes the rational denominators positive.
  have hkey : B1 * (3 + α) ≤ α := (le_div_iff₀ h3).mp hbeta
  have hB1lt : B1 < 1 := hbeta.trans_lt ((div_lt_one h3).mpr (by linarith))
  have hone : 0 < 1 - B1 := sub_pos.mpr hB1lt
  -- The elementary terms.
  have t1 : B1 / (2 * α * (1 - B1)) ≤ 1 / 6 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hkey]
  have t2 : B1 / (4 * α) ≤ 1 / (4 * (3 + α)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hkey]
  have t4 : B1 / (4 * α * M n) ≤ 1 / (4 * M n * (3 + α)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right hkey hM.le]
  -- The integral term.
  have hfeas : (a * x) ^ 2 ≤ a ^ 2 := by
    simpa only [mul_pow, mul_one] using mul_le_mul_of_nonneg_left hx (sq_nonneg a)
  have hcle : c n α ≤ a * x := c_le_mul hn2 hα hα0 hbeta
  have hr : (0 : ℝ) ≤ ((n : ℝ) - 4) / 2 := by linarith
  have hI : (∫ t in (0 : ℝ)..1, t ^ 3 *
        Real.normalizedQuadratic (a * x) (a ^ 2) t ^ (((n : ℝ) - 4) / 2)) ≤
      ∫ t in (0 : ℝ)..1, t ^ 3 * Q n α t ^ (((n : ℝ) - 4) / 2) := by
    simpa only [Q_eq_normalizedQuadratic, hA] using
      Real.integral_normalizedQuadratic_le_of_le_coeff hcle hfeas hr 3
  have hInn : (0 : ℝ) ≤ ∫ t in (0 : ℝ)..1, t ^ 3 *
      Real.normalizedQuadratic (a * x) (a ^ 2) t ^ (((n : ℝ) - 4) / 2) := by
    refine intervalIntegral.integral_nonneg (by norm_num) ?_
    intro u hu
    exact mul_nonneg (pow_nonneg hu.1 3)
      (Real.rpow_nonneg (Real.normalizedQuadratic_nonneg hfeas u) _)
  have hnsub : (0 : ℝ) ≤ (n : ℝ) - 2 := by linarith
  have hpre : (0 : ℝ) ≤ (a ^ 2) ^ 2 * n * M n * ((n : ℝ) - 2) := by positivity
  have hcoef : (a ^ 2) ^ 2 * n * M n * ((n : ℝ) - 2) * B1 / (4 * α)
      ≤ A n α ^ 2 * n * M n * ((n : ℝ) - 2) / (4 * (3 + α)) := by
    rw [hA, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right hkey hpre]
  have hcnn : (0 : ℝ) ≤ A n α ^ 2 * n * M n * ((n : ℝ) - 2) / (4 * (3 + α)) := by
    rw [hA]
    positivity
  have t5 := mul_le_mul hcoef hI hInn hcnn
  rw [R]
  linarith only [h1le, t1, t2, t4, t5]

end Sendov.Classical
