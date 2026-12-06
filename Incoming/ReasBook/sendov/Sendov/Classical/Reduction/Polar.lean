/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Tao
ReasBook module-path adaptation: Chengliang Tan.
-/
module

public import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.PolarIntegral
public import ReasLib.Analysis.SpecialFunctions.QuadraticIntegrals

/-!
# From the raw polar inequality to its `α`, `β(1)` form

This is `(1Q) ⟹ (lt)` of the blog post: the raw polar inequality

  `1 ≤ ∫₀¹ (a² + 2atx(1-a²) + t²(1-a²)²)^((n-1)/2) dt`

implies

  `1 ≤ ∫₀¹ exp(α(-1 + (2-β(1))t)) dt`.

The step is pointwise, and it is remarkably tight.  Writing `β(1) = 1 - 2ax + a²` and
`α = (n-1)(1-a²)/2`, one has the *identity*

  `1 + (1-a²)(-1 + (2-β(1))t) - P(t) = (1-a²)² (t - t²)`,

so the only inequality used in the whole implication is `t² ≤ t` on `[0,1]` — with equality at
both endpoints — followed by `1 + y ≤ exp y`.  Raising to the power `(n-1)/2` then turns
`(1-a²)/2 · (n-1)` into `α`.

The blog post states `(lt)` with a strict inequality.  Nothing downstream needs that: every
later use of `(beta-bound)` is non-strict, so this file proves the non-strict form and avoids
having to argue that the integrand is strictly smaller on a set of positive measure.

## Main statements

* `Sendov.Classical.Ppolar_le_lin`: the pointwise identity-with-`t² ≤ t`;
* `Sendov.Classical.polar_exp`: `(1Q) ⟹ (lt)`.
-/

namespace Sendov.Classical

open MeasureTheory

/- (at) -/
#check (@_root_.Sendov.Classical.Ppolar_le_lin :
  ∀ {t : ℝ} (a x : ℝ), 0 ≤ t → t ≤ 1 →
    Ppolar a x t ≤ 1 + (1 - a ^ 2) * (-1 + (2 - Real.normalizedQuadratic (a * x) (a ^ 2) 1) * t))

#check (@_root_.Sendov.Classical.Ppolar_rpow_le :
  ∀ {n : ℕ} {a x t α : ℝ}, 2 ≤ n → x ^ 2 ≤ 1 →
    α = M n * (1 - a ^ 2) / 2 → 0 ≤ t → t ≤ 1 →
    Ppolar a x t ^ (((n : ℝ) - 1) / 2) ≤
      Real.exp (α * (-1 + (2 - Real.normalizedQuadratic (a * x) (a ^ 2) 1) * t)))

/- sendov | Sendov.Classical.Reduction | HigherDerivativeSendov_2026.Sendov.Classical.Reduction.Polar
   (1Q) ⟹ (lt) -/
#check (@_root_.Sendov.Classical.polar_exp :
  ∀ {n : ℕ} {a x α : ℝ}, 2 ≤ n → x ^ 2 ≤ 1 →
    α = M n * (1 - a ^ 2) / 2 →
    (1 ≤ ∫ t in (0 : ℝ)..1, Ppolar a x t ^ (((n : ℝ) - 1) / 2)) →
    1 ≤ ∫ t in (0 : ℝ)..1,
      Real.exp (α * (-1 + (2 - Real.normalizedQuadratic (a * x) (a ^ 2) 1) * t)))

end Sendov.Classical
