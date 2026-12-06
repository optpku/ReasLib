/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Tao
ReasBook module-path adaptation: Chengliang Tan.
-/
module

public import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.PolarIntegral
public import ReasLib.Analysis.SpecialFunctions.ExponentialIntegrals
public import ReasLib.Analysis.SpecialFunctions.QuadraticIntegrals
public import ReasLib.Analysis.SpecialFunctions.SinhBounds

/-!
# The simplified polar inequality `β(1) ≤ α/(3+α)`

This is `(lt) ⟹ (beta-bound)`.  Evaluating the integral,

  `∫₀¹ exp(α(-1 + (2-B)t)) dt = e^{-u} · sinh h / h`,   `u = αB/2`,  `h = α(2-B)/2`,

so `(lt)` says `e^u ≤ sinh h / h`, and `Real.log_sinh_div_le` turns that into
`u ≤ √(h²+9) - 3`.  Since `h = α - u`, squaring `u + 3 ≤ √((α-u)² + 9)` gives
`u(6 + 2α) ≤ α²`, that is `B ≤ α/(3+α)`.

The constant `3` is optimal. At `B = α/(3+α)`, the integral minus one is
`-α⁴/1080 + O(α⁵)`, so the bound is tight through cubic order at `α = 0`.
For any proposed `C > 3`, choose `3 < D < C` and take `B = α/(D+α)`.
The integral minus one then has leading term `(1/6 - 1/(2D)) * α²`, which is positive
for sufficiently small positive `α`, while `B > α/(C+α)`.

One degenerate case has to be cleared first, and `(lt)` clears it: if `B ≥ 2` then the
integrand is at most `e^{-α} < 1` throughout, so the integral is below `1`.  Hence `B < 2` and
`h > 0`, which is what the `sinh` estimate needs.

## Main statements

* `intervalIntegral.integral_exp_mul` evaluates the real scaled exponential integral.
* `Sendov.Classical.integral_polar_exp_eq_sinh` gives the hyperbolic-sine form of the integral in `(lt)`.
* `Sendov.Classical.integral_polar_exp_eq_sub` gives its endpoint form.
* `Sendov.Classical.beta_lt_two` gives `B < 2` from `(lt)`.
* `Sendov.Classical.beta_le` gives `B ≤ α/(3+α)` from `(lt)` for `B ≥ 0`.
* `Sendov.Classical.log_le_alpha_mul` gives the logarithmic half of `(beta-bound)`
  for `B = β(1) ≤ 1`.
-/

open MeasureTheory

#check (@_root_.intervalIntegral.integral_exp_mul :
  ∀ {c : ℝ}, c ≠ 0 → ∀ a b : ℝ,
    (∫ t in a..b, Real.exp (c * t)) = (Real.exp (c * b) - Real.exp (c * a)) / c)

#check (@_root_.Sendov.Classical.integral_polar_exp_eq_sinh :
  ∀ {α B : ℝ}, 0 < α → B < 2 →
    (∫ t in (0 : ℝ)..1, Real.exp (α * (-1 + (2 - B) * t))) =
      Real.exp (-(α * B / 2)) * (Real.sinh (α * (2 - B) / 2) / (α * (2 - B) / 2)))

#check (@_root_.Sendov.Classical.integral_polar_exp_eq_sub :
  ∀ {α B : ℝ}, 0 < α → B < 2 →
    (∫ t in (0 : ℝ)..1, Real.exp (α * (-1 + (2 - B) * t))) =
      (Real.exp (α * (1 - B)) - Real.exp (-α)) / (α * (2 - B)))

#check (@_root_.Sendov.Classical.beta_lt_two :
  ∀ {α B : ℝ}, 0 < α →
    (1 ≤ ∫ t in (0 : ℝ)..1, Real.exp (α * (-1 + (2 - B) * t))) → B < 2)

/- sendov | Sendov.Classical.Reduction | HigherDerivativeSendov_2026.Sendov.Classical.Reduction.BetaBound -/
#check (@_root_.Sendov.Classical.beta_le :
  ∀ {α B : ℝ}, 0 < α → 0 ≤ B →
    (1 ≤ ∫ t in (0 : ℝ)..1, Real.exp (α * (-1 + (2 - B) * t))) → B ≤ α / (3 + α))

#check (@_root_.Sendov.Classical.log_le_alpha_mul :
  ∀ {α B : ℝ}, 0 < α → B ≤ 1 →
    (1 ≤ ∫ t in (0 : ℝ)..1, Real.exp (α * (-1 + (2 - B) * t))) →
    Real.log α ≤ α * (1 - B))
