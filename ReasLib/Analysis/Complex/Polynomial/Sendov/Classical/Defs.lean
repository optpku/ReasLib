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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Numerical quantities for the classical Sendov reduction

The degree and normalization parameter determine the coefficients of a quadratic.
An interval integral involving a real power of this quadratic enters the numerical bound.
-/

@[expose] public section

namespace Sendov.Classical

/-- The real degree shift `M n = (n : ℝ) - 1` used in the coefficients and numerical bound. -/
noncomputable def M (n : ℕ) : ℝ := (n : ℝ) - 1

/-- The squared-radius parameter `A n α = 1 - 2α/(n-1)`, obtained by solving
`α = (n-1)(1-a²)/2` for `a²`. Its square represents `a⁴` in the numerical bound. -/
noncomputable def A (n : ℕ) (α : ℝ) : ℝ := 1 - 2 * α / M n

/-- The coefficient `c n α = 1 - α/(n-1) - α/(2(3+α))` obtained for the product `a * x`
when the endpoint value `β(1) = 1 - 2 a x + a²` is replaced by `α/(3+α)`. -/
noncomputable def c (n : ℕ) (α : ℝ) : ℝ := 1 - α / M n - α / (2 * (3 + α))

/-- The quadratic `Q n α t = 1 - 2 * c n α * t + A n α * t^2` obtained from
`β(t) = 1 - 2 a x t + a² t²` by substituting `c n α` for `a * x` and `A n α` for `a²`.
Its value at `t = 1` is `α/(3+α)`. -/
noncomputable def Q (n : ℕ) (α : ℝ) (t : ℝ) : ℝ := 1 - 2 * c n α * t + A n α * t ^ 2

/-- The numerical bound `R n α` in the classical Sendov reduction is the sum of
`1/6 + 1/(4(3+α)) + 1/(2(n-1)) + 1/(4(n-1)(3+α))` and the interval integral of
`t³ * Q n α t ^ (((n : ℝ) - 4) / 2)` over `0..1`, weighted by
`A n α ^ 2 * n * (n-1) * (n-2) / (4(3+α))`. -/
noncomputable def R (n : ℕ) (α : ℝ) : ℝ :=
  1 / 6 + 1 / (4 * (3 + α)) + 1 / (2 * M n) + 1 / (4 * M n * (3 + α)) +
    A n α ^ 2 * n * M n * ((n : ℝ) - 2) / (4 * (3 + α)) *
      ∫ t in (0 : ℝ)..1, t ^ 3 * Q n α t ^ (((n : ℝ) - 4) / 2)

end Sendov.Classical
