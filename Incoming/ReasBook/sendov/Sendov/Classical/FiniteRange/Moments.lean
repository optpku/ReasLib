/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Tao
ReasBook module-path adaptation: Chengliang Tan.
-/
module

public import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.Bounds
public import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.Moments
import ReasLib.Algebra.Polynomial.QuadraticPowers

/-!
# Polynomial moments

The integrals `∫ t in 0..1, t ^ 3 * Q ^ k` appearing in `Sendov.Classical.R` are, for natural `k`,
integrals of polynomials, hence exactly computable.

Expanding `Q = 1 + bt + dt²` by the binomial theorem twice gives

  `(1 + bt + dt²) ^ k = ∑ i < k+1, ∑ l < i+1, C(k,i) C(i,l) bˡ d^(i-l) t^(2i-l)`

(`pow_one_add_mul_add_mul_sq`), and integrating `t ^ 3` times this term by term gives

  `∫ t in 0..1, t ^ 3 * Q ^ k = ∑ i < k+1, ∑ l < i+1, C(k,i) C(i,l) bˡ d^(i-l) / (2i-l+4)`

(`Sendov.Classical.integral_moment`), with `b = -2c` and `d = A`.  This is formula `(M)` of the
informal plan.  Every degree of the finite range reduces to this finite sum: even degrees
use it directly with `k = (n-4)/2`, and odd degrees use it for `k` and `k+1` after
`Sendov.Classical.integral_rpow_le` has removed the square root.

Note that no hypothesis on `c`, `A` or `α` is needed here — the identity is a polynomial
one.  Feasibility is required only for the odd-degree reduction, never for the moments.
-/

namespace Sendov.Classical

open MeasureTheory Finset

/- sendov | Sendov.Classical.FiniteRange | HigherDerivativeSendov_2026.Sendov.Classical.FiniteRange.Moments -/
#check (_root_.Sendov.Classical.integral_moment : ∀ (n : ℕ) (α : ℝ) (k : ℕ),
  (∫ t in (0 : ℝ)..1, t ^ 3 * Q n α t ^ k) = mom n α k)

#check (_root_.Sendov.Classical.mom : ℕ → ℝ → ℕ → ℝ)

#check (_root_.pow_one_add_mul_add_mul_sq : ∀ (b d t : ℝ) (k : ℕ),
  (1 + b * t + d * t ^ 2) ^ k
    = ∑ i ∈ range (k + 1), ∑ l ∈ range (i + 1),
        ((k.choose i : ℝ) * (i.choose l) * b ^ l * d ^ (i - l)) * t ^ (2 * i - l))

#check (_root_.Sendov.Classical.t3_mul_Q_pow : ∀ (n : ℕ) (α t : ℝ) (k : ℕ),
  t ^ 3 * Q n α t ^ k
    = ∑ i ∈ range (k + 1), ∑ l ∈ range (i + 1),
        ((k.choose i : ℝ) * (i.choose l) * (-2 * c n α) ^ l * A n α ^ (i - l))
          * t ^ (2 * i - l + 3))

#check (_root_.Sendov.Classical.integral_poly7 : ∀ (a₀ a₁ a₂ a₃ a₄ : ℝ),
  (∫ t in (0 : ℝ)..1, (a₀ * t ^ 3 + a₁ * t ^ 4 + a₂ * t ^ 5 + a₃ * t ^ 6 + a₄ * t ^ 7))
    = a₀ / 4 + a₁ / 5 + a₂ / 6 + a₃ / 7 + a₄ / 8)

#check (fun (a : ℝ) (m : ℕ) =>
  (_root_.intervalIntegral.intervalIntegrable_pow m).const_mul a :
  ∀ (a : ℝ) (m : ℕ), IntervalIntegrable (fun t : ℝ => a * t ^ m) volume 0 1)

end Sendov.Classical
