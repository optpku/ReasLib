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
import ReasLib.Analysis.SpecialFunctions.Pow

/-!
# From the raw origin inequality to its `α`, `β(1)` form

This is `(origin-exact) + (beta-bound) ⟹ (1le)`.  The work is in replacing

  `∫₀¹ t β(t)^((n-2)/2) dt`

by a Beta value plus the `t³` integral that `stat` is stated with.  Writing `β` as a sum of
squares, `β(t) = (1-axt)² + a²t²(1-x²)`, the blog post applies the mean value theorem to
`s ↦ ((1-axt)² + s)^((n-2)/2)`.  Here that step is Bernoulli's inequality instead: dividing

  `(P+Q)^p ≤ P^p + p Q (P+Q)^(p-1)`

through by `(P+Q)^p` turns it into `1 ≤ θ^p + p(1-θ)` at `θ = P/(P+Q)`, which is exactly
`one_add_mul_self_le_rpow_one_add`.  No derivative and no mean value theorem is needed.

After that, `∫₀¹ t (1-axt)^(n-2) dt` is enlarged to `[0, 1/ax]` — legitimate since `ax ≤ 1` and
the integrand stays nonnegative — and evaluated by `intervalIntegral.integral_mul_rpow_one_sub_mul`,
the `k = 1` Beta integral for the linear chord.  What is left is algebra in `α` and `β(1)`, using
`1 - x² ≤ β(1)` (which is `(x-a)² ≥ 0`) and `ax = 1 - β(1)/2 - α/(n-1)`.

`(beta-bound)` enters only through `β(1) < 1`, which is what makes `x > a/2 > 0`, hence `1/x²`
finite and `1/(ax) ≥ 1`.

## Main statements

* `Real.rpow_add_le_of_one_le`: the Bernoulli form of the mean-value step;
* `Sendov.Classical.beta_split`: the pointwise consequence for `β`;
* `Sendov.Classical.integral_beta_split`: the linear moment bound with the evaluated Beta term;
* `Sendov.Classical.one_le_of_origin`: `(origin-exact) + (beta-bound) ⟹ (1le)`.
-/

open MeasureTheory Sendov.Classical

/- sendov | Sendov.Classical.Reduction | HigherDerivativeSendov_2026.Sendov.Classical.Reduction.Simplified
The raw origin inequality and the strict endpoint bound imply (1le).
-/
#check (@_root_.Sendov.Classical.one_le_of_origin :
  ∀ {n : ℕ} {a x α : ℝ}
    (hn : 5 ≤ n) (ha : 0 < a) (ha1 : a < 1) (hx : x ^ 2 ≤ 1)
    (hα : α = M n * (1 - a ^ 2) / 2) (hα0 : 0 < α)
    (hB1lt : Real.normalizedQuadratic (a * x) (a ^ 2) 1 < 1)
    (horigin : 2 * α + a * x ≤ (1 - x ^ 2) / (2 * M n)
      + a ^ 2 * n * M n * ∫ t in (0 : ℝ)..1, t * Real.normalizedQuadratic (a * x) (a ^ 2) t ^ (((n : ℝ) - 2) / 2)),
    1 ≤ Real.normalizedQuadratic (a * x) (a ^ 2) 1 / (2 * α * (1 - Real.normalizedQuadratic (a * x) (a ^ 2) 1))
      + Real.normalizedQuadratic (a * x) (a ^ 2) 1 / (4 * α)
      + 1 / (2 * M n)
      + Real.normalizedQuadratic (a * x) (a ^ 2) 1 / (4 * α * M n)
      + (a ^ 2) ^ 2 * n * M n * ((n : ℝ) - 2) *
          Real.normalizedQuadratic (a * x) (a ^ 2) 1 / (4 * α)
        * ∫ t in (0 : ℝ)..1, t ^ 3 *
            Real.normalizedQuadratic (a * x) (a ^ 2) t ^ (((n : ℝ) - 4) / 2))

#check (@_root_.Real.rpow_add_le_of_one_le : ∀ {P Q p : ℝ},
  0 ≤ P → 0 < P + Q → 1 ≤ p → (P + Q) ^ p ≤ P ^ p + p * Q * (P + Q) ^ (p - 1))

#check (@_root_.Sendov.Classical.beta_split :
  ∀ {n : ℕ} {a x t : ℝ}
    (hn : 5 ≤ n) (ha : 0 < a) (ha1 : a < 1) (hx : x ^ 2 ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1),
    Real.normalizedQuadratic (a * x) (a ^ 2) t ^ (((n : ℝ) - 2) / 2)
      ≤ (1 - a * x * t) ^ ((n : ℝ) - 2)
        + ((n : ℝ) - 2) / 2 * (a ^ 2 * t ^ 2 * (1 - x ^ 2))
          * Real.normalizedQuadratic (a * x) (a ^ 2) t ^ (((n : ℝ) - 4) / 2))

#check (@_root_.Sendov.Classical.integral_beta_split :
  ∀ {n : ℕ} {a x : ℝ}
    (hn : 5 ≤ n) (ha : 0 < a) (ha1 : a < 1) (hx : x ^ 2 ≤ 1)
    (hax : 0 < a * x),
    (∫ t in (0 : ℝ)..1, t * Real.normalizedQuadratic (a * x) (a ^ 2) t ^ (((n : ℝ) - 2) / 2))
      ≤ 1 / ((a * x) ^ 2 * (((n : ℝ) - 1) * (n : ℝ)))
        + ((n : ℝ) - 2) / 2 * (a ^ 2 * (1 - x ^ 2))
          * ∫ t in (0 : ℝ)..1, t ^ 3 * Real.normalizedQuadratic (a * x) (a ^ 2) t ^ (((n : ℝ) - 4) / 2))
