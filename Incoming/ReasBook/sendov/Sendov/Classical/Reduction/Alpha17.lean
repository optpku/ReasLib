/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Tao
ReasBook module-path adaptation: Chengliang Tan.
-/

module

public import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.OriginBounds
public import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.EndpointBounds
public import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.PolarIntegral
import ReasLib.Analysis.SpecialFunctions.Exponential
import ReasLib.Analysis.SpecialFunctions.Logarithm

/-!
# The bound `α ≤ 17`

This is `(beta-bound) + (origin-exact) ⟹ (17)`, the last link of the chain.  Suppose `α > 17`.
Feasibility gives `n - 1 ≥ 2α > 34`, so `n ≥ 36`, and after discarding `ax > 0` and bounding
`1 - x² ≤ 1`, `(origin-exact)` reads

  `2α ≤ 1/(2(n-1)) + a² n (n-1) ∫₀¹ t β(t)^((n-2)/2) dt`.

Here `β(t) = Real.normalizedQuadratic (a * x) (a²) t`.
The linear chord bound `Real.integral_mul_normalizedQuadratic_le_tail` splits the
integral into a scaled Beta value plus `β(1)^((n-2)/2)/2`.  Both halves of `(beta-bound)` are then
used, and this is the only place where the logarithmic half is needed:

* `x² ≥ 1 - β(1) ≥ log α / α` turns the Beta term into `4α/log α`;
* `β(1) ≤ e^{β(1)-1} ≤ α^{-1/α}` makes the second term decay geometrically.

Dividing by `α` leaves `2 ≤ 1/(2(n-1)α) + 4/log α + T`, and the substitution
`v := (n-1)/(2α) - 1` (the write-up's `u = a²/(1-a²)`) turns `T` into
`v(2(v+1) + 1/α) α^{-v} · α^{1/(2α)}`, which is bounded by an ordinary polynomial inequality
after four terms of the exponential series. The proof bounds the three pieces by
`1/(68α)`, `1.41343`, and `0.50543`. Their sum is less than `1.920` when `α > 17`.

The write-up uses `∫₀^∞ t e^{-ct} dt` here and reaches `1.948`; the Beta route used instead
reaches `1.817` with sharper numerical estimates.

## Main statements

* `Real.log_le_div_exp_one` bounds the logarithm and `Real.exp_le_one_div_one_sub`
  bounds the exponential.
* `Sendov.Classical.alpha_le_seventeen` gives `α ≤ 17` from the two endpoint estimates
  and the raw origin inequality.
-/

/- sendov | Sendov.Classical.Reduction | HigherDerivativeSendov_2026.Sendov.Classical.Reduction.Alpha17
The rational and logarithmic endpoint bounds and the raw origin inequality force `α ≤ 17`.
-/
#check (_root_.Sendov.Classical.alpha_le_seventeen :
  ∀ {n : ℕ} {a x α : ℝ}, 5 ≤ n → 0 < a → a < 1 → x ^ 2 ≤ 1 →
    α = Sendov.Classical.M n * (1 - a ^ 2) / 2 →
    Real.normalizedQuadratic (a * x) (a ^ 2) 1 ≤ α / (3 + α) →
    Real.log α ≤ α * (1 - Real.normalizedQuadratic (a * x) (a ^ 2) 1) →
    2 * α + a * x ≤ (1 - x ^ 2) / (2 * Sendov.Classical.M n)
      + a ^ 2 * n * Sendov.Classical.M n * (∫ t in (0 : ℝ)..1,
        t * Real.normalizedQuadratic (a * x) (a ^ 2) t ^ (((n : ℝ) - 2) / 2)) →
    α ≤ 17)

#check (_root_.Real.log_le_div_exp_one : ∀ {t : ℝ}, 0 < t → Real.log t ≤ t / Real.exp 1)
#check (_root_.Real.exp_le_one_div_one_sub : ∀ {z : ℝ}, z < 1 → Real.exp z ≤ 1 / (1 - z))
