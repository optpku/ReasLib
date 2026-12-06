/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Tao
ReasBook module-path adaptation: Chengliang Tan.
-/
module

public import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.EndpointBounds
public import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.PolarIntegral
public import ReasLib.Analysis.SpecialFunctions.ExponentialIntegrals
public import ReasLib.Analysis.SpecialFunctions.QuadraticIntegrals
public import ReasLib.Analysis.SpecialFunctions.SinhBounds

/-!
# From `(1le)` to `stat`

This is `(1le) + (beta-bound) ⟹ stat`.  The right-hand side of `(1le)`,

  `β(1)/(2α(1-β(1))) + β(1)/(4α) + 1/(2(n-1)) + β(1)/(4α(n-1))`
      `+ a⁴ n(n-1)(n-2) β(1)/(4α) ∫₀¹ t³ β(t)^((n-4)/2) dt`,

is monotone increasing in `β(1)`, so `(beta-bound)` lets `β(1)` be replaced throughout by
`α/(3+α)`.  Under that substitution every term becomes the corresponding term of `Sendov.Classical.R`:
`β(1)/(2α(1-β(1)))` becomes `1/6`, `β(1)/(4α)` becomes `1/(4(3+α))`, and `ax`, which is
`1 - β(1)/2 - α/(n-1)`, becomes exactly `Sendov.Classical.c n α`.

Monotonicity of the integral term uses that `ax` decreases as `β(1)` grows and
`Real.normalizedQuadratic` decreases in its first coefficient on `[0,1]`. The integrand
therefore grows, as in `Real.integral_normalizedQuadratic_le_of_le_coeff`. At the original
coefficient `ax`, the condition `x² ≤ 1` gives `(ax)² ≤ a²` and hence `0 ≤ β(t)`.
Pointwise comparison then gives nonnegativity at the substituted coefficient, as in
`Sendov.Classical.integral_anti` for the batching argument. For feasibility, squaring
`0 < c n α ≤ ax` gives `(c n α)² ≤ (ax)² ≤ a² = A n α`.

## Main statements

* `Sendov.Classical.mul_eq_one_sub_beta_half` (also available here as `Sendov.Classical.mul_eq_c`)
  recovers `ax = 1 - β(1)/2 - α/(n-1)`.
* `Sendov.Classical.c_le_mul` gives `c n α ≤ ax` under `(beta-bound)`.
* `Sendov.Classical.feasible_of_beta` gives `(c n α)² ≤ A n α` when also `x² ≤ 1`.
* `Sendov.Classical.stat_of_one_le`: `(1le) + (beta-bound) ⟹ 1 ≤ R n α`.
-/

public section

namespace Sendov.Classical

open MeasureTheory

/- sendov | Sendov.Classical.Reduction | HigherDerivativeSendov_2026.Sendov.Classical.Reduction.Stat -/
#check (@_root_.Sendov.Classical.stat_of_one_le :
  ∀ {n : ℕ} {a x α : ℝ}
    (hn : 5 ≤ n) (hx : x ^ 2 ≤ 1)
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
            Real.normalizedQuadratic (a * x) (a ^ 2) t ^ (((n : ℝ) - 4) / 2)), 1 ≤ R n α)

#check (@_root_.Sendov.Classical.mul_eq_one_sub_beta_half :
  ∀ {n : ℕ} {a x α : ℝ}, 2 ≤ n → α = M n * (1 - a ^ 2) / 2 →
    a * x = 1 - Real.normalizedQuadratic (a * x) (a ^ 2) 1 / 2 - α / M n)

#check (@_root_.Sendov.Classical.c_le_mul :
  ∀ {n : ℕ} {a x α : ℝ}, 2 ≤ n → α = M n * (1 - a ^ 2) / 2 → 0 < α →
    Real.normalizedQuadratic (a * x) (a ^ 2) 1 ≤ α / (3 + α) → c n α ≤ a * x)

#check (@_root_.Sendov.Classical.feasible_of_beta :
  ∀ {n : ℕ} {a x α : ℝ}, 2 ≤ n → x ^ 2 ≤ 1 → α = M n * (1 - a ^ 2) / 2 → 0 < α →
    Real.normalizedQuadratic (a * x) (a ^ 2) 1 ≤ α / (3 + α) → c n α ^ 2 ≤ A n α)

/-- For the normalized parameter `α = M n * (1 - a ^ 2) / 2` and `2 ≤ n`, the quadratic
endpoint `β(1) = 1 - 2ax + a²` gives `ax = 1 - β(1)/2 - α/(n-1)`. -/
theorem mul_eq_c {n : ℕ} {a x α : ℝ} (hn : 2 ≤ n)
    (hα : α = M n * (1 - a ^ 2) / 2) :
    a * x = 1 - Real.normalizedQuadratic (a * x) (a ^ 2) 1 / 2 - α / M n :=
  Sendov.Classical.mul_eq_one_sub_beta_half hn hα

end Sendov.Classical
