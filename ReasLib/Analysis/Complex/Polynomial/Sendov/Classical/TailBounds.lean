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

/-!
# Tail bounds for the classical Sendov quadratic

A cubic-weighted moment is bounded by a scaled Beta term and an endpoint term.
This yields an elementary upper bound for the numerical quantity `R`.
-/

@[expose] public section

namespace Sendov.Classical

open MeasureTheory

variable {n : ℕ} {α : ℝ}

/-- For `2 ≤ n`, `0 ≤ α`, `c n α ^ 2 ≤ A n α`, and `0 < c n α`, the cubic-weighted
moment of `Q n α` at positive real exponent `r` is bounded by the scaled Beta term plus
the endpoint value `(α / (3 + α)) ^ r` divided by four. -/
theorem integral_le_tail (hn : 2 ≤ n) (hα : 0 ≤ α) (hfeas : c n α ^ 2 ≤ A n α)
    (hc : 0 < c n α) {r : ℝ} (hr : 0 < r) :
    (∫ t in (0 : ℝ)..1, t ^ 3 * Q n α t ^ r)
      ≤ 6 / (c n α ^ 4 * ((r + 1) * (r + 2) * (r + 3) * (r + 4)))
        + (α / (3 + α)) ^ r / 4 := by
  have h := Real.integral_cube_mul_normalizedQuadratic_le_tail hfeas hc (c_le_one hn hα) hr
  rw [← Q_one hn hα]
  simpa only [Q_eq_normalizedQuadratic] using h

/-- The elementary expression obtained from `R n α` by replacing its moment with the
sum of the scaled Beta term `6 / (c n α ^ 4 * ((r + 1) * (r + 2) * (r + 3) * (r + 4)))`
and the endpoint term `(α / (3 + α)) ^ r / 4`, where `r = ((n : ℝ) - 4) / 2`. -/
noncomputable def U (n : ℕ) (α : ℝ) : ℝ :=
  1 / 6 + 1 / (4 * (3 + α)) + 1 / (2 * M n) + 1 / (4 * M n * (3 + α))
    + A n α ^ 2 * n * M n * ((n : ℝ) - 2) / (4 * (3 + α))
      * (6 / (c n α ^ 4 *
            ((((n : ℝ) - 4) / 2 + 1) * (((n : ℝ) - 4) / 2 + 2) * (((n : ℝ) - 4) / 2 + 3)
              * (((n : ℝ) - 4) / 2 + 4)))
        + (α / (3 + α)) ^ (((n : ℝ) - 4) / 2) / 4)

/-- For `5 ≤ n` and `0 ≤ α`, feasibility `c n α ^ 2 ≤ A n α` and positivity of `c n α`
give the integral-free bound `R n α ≤ U n α`. -/
theorem R_le_U (hn : 5 ≤ n) (hα : 0 ≤ α) (hfeas : c n α ^ 2 ≤ A n α) (hc : 0 < c n α) :
    R n α ≤ U n α := by
  have hnR : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hr : (0 : ℝ) < ((n : ℝ) - 4) / 2 := by linarith
  exact R_le_of_integral_le (by omega) hα (integral_le_tail (by omega) hα hfeas hc hr)

end Sendov.Classical
