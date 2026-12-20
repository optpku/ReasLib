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

public import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.PolarIntegral
import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.OriginBounds
import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.EndpointBounds
import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.StatBound
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega

/-!
# Incompatibility of the classical Sendov integral inequalities

The polar and origin integral inequalities give endpoint estimates and incompatible bounds on
the numerical quantity `R n α` for degrees `n ≥ 5`.
-/

public section

namespace Sendov.Classical

open MeasureTheory

/-- For a natural degree `n ≥ 5`, a real radius `0 < a < 1`, and `x² ≤ 1`, set
`α = M n * (1 - a²) / 2`. The raw polar lower bound on the integral of the
`((n - 1) / 2)`-power of `Ppolar a x` and the raw origin inequality involving
the weighted `((n - 2) / 2)`-power of the normalized quadratic cannot both hold. -/
theorem polar_origin_incompatible {n : ℕ} (hn : 5 ≤ n) {a x α : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hx : x ^ 2 ≤ 1)
    (hα : α = M n * (1 - a ^ 2) / 2)
    (hpolar : 1 ≤ ∫ t in (0 : ℝ)..1, Ppolar a x t ^ (((n : ℝ) - 1) / 2))
    (horigin : 2 * α + a * x ≤ (1 - x ^ 2) / (2 * M n)
      + a ^ 2 * n * M n * ∫ t in (0 : ℝ)..1,
        t * Real.normalizedQuadratic (a * x) (a ^ 2) t ^ (((n : ℝ) - 2) / 2)) :
    False := by
  have hn2 : 2 ≤ n := by omega
  have hα0 : 0 < α := alpha_pos hn2 ha1 ha.le hα
  have h3 : (0 : ℝ) < 3 + α := by linarith
  have hfeas : (a * x) ^ 2 ≤ a ^ 2 := by
    simpa only [mul_pow, mul_one] using mul_le_mul_of_nonneg_left hx (sq_nonneg a)
  have hB0 : 0 ≤ Real.normalizedQuadratic (a * x) (a ^ 2) 1 :=
    Real.normalizedQuadratic_nonneg hfeas 1
  -- The polar integral gives both endpoint bounds.
  have hlt := polar_exp hn2 hx hα hpolar
  have hbeta : Real.normalizedQuadratic (a * x) (a ^ 2) 1 ≤ α / (3 + α) :=
    beta_le hα0 hB0 hlt
  have hB1lt : Real.normalizedQuadratic (a * x) (a ^ 2) 1 < 1 := by
    have : α / (3 + α) < 1 := by rw [div_lt_one h3]; linarith
    linarith
  have hlogb : Real.log α ≤ α * (1 - Real.normalizedQuadratic (a * x) (a ^ 2) 1) :=
    log_le_alpha_mul hα0 hB1lt.le hlt
  -- The origin inequality bounds α and gives a lower bound on R.
  have h17 : α ≤ 17 := alpha_le_seventeen hn ha ha1 hx hα hbeta hlogb horigin
  have h1le := one_le_of_origin hn ha ha1 hx hα hα0 hB1lt horigin
  have hstat : 1 ≤ R n α := stat_of_one_le hn hx hα hα0 hbeta h1le
  exact stat_contradiction hn hα0.le h17 (feasible_of_beta hn2 hx hα hα0 hbeta) hstat

end Sendov.Classical
