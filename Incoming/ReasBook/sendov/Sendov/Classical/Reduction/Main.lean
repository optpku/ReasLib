/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Tao
ReasBook module-path adaptation: Chengliang Tan.
-/
module

public import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.IntegralIncompatibility
public import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.OriginBounds
public import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.EndpointBounds
public import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.StatBound

/-!
# The polar and origin inequalities are incompatible

This is the top of the development.  The blog post's argument, after the complex-analytic part
that is not formalized here, produces two inequalities about a degree `n`, a zero `0 < a < 1`
and the real part `x` of the mean of the reciprocal critical-point data:

* the **raw polar inequality** `(1Q)`, `1 ≤ ∫₀¹ P(t)^((n-1)/2) dt`;
* the **raw origin inequality** `(origin-exact)`.

`Sendov.Classical.polar_origin_incompatible` says they cannot both hold for `n ≥ 5`.  Neither statement
mentions a polynomial or a complex number, so the theorem is a self-contained assertion about
two real numbers.

## The chain

```
                      polar_exp            beta_le
   (1Q)  ─────────────────────▶  (lt)  ─────────────────▶  β(1) ≤ α/(3+α)
                                   │                            │
                                   │ log_le_alpha_mul           │
                                   ▼                            │
                          log α ≤ α(1-β(1))                     │
                                   │                            │
   (origin-exact) ─────────────────┴──────────────────▶  α ≤ 17 │
          │              alpha_le_seventeen                     │
          │ one_le_of_origin                                    │
          ▼                                                     ▼
        (1le) ───────────────────────────────────────────▶  1 ≤ R n α
                          stat_of_one_le                        │
                                                                │ stat_contradiction
                                                                ▼
                                                              False
```

Both halves of `(beta-bound)` are needed, and each is used exactly once: the rational half
`β(1) ≤ α/(3+α)` by `Sendov.Classical.stat_of_one_le`, to substitute for `β(1)` in `(1le)`, and the
logarithmic half by `Sendov.Classical.alpha_le_seventeen`, to bound `1/x²`.

## Main statements

* `Sendov.Classical.polar_origin_incompatible`: the two raw inequalities have no common solution.
-/

namespace Sendov.Classical

open MeasureTheory

/- sendov | Sendov.Classical.Reduction | HigherDerivativeSendov_2026.Sendov.Classical.Reduction.Main
The raw polar inequality `(1Q)` and the raw origin inequality `(origin-exact)` are incompatible. -/
#check (_root_.Sendov.Classical.polar_origin_incompatible :
  ∀ {n : ℕ}, 5 ≤ n → ∀ {a x α : ℝ},
    0 < a → a < 1 → x ^ 2 ≤ 1 →
    α = M n * (1 - a ^ 2) / 2 →
    (1 ≤ ∫ t in (0 : ℝ)..1, Ppolar a x t ^ (((n : ℝ) - 1) / 2)) →
    (2 * α + a * x ≤ (1 - x ^ 2) / (2 * M n)
      + a ^ 2 * n * M n * ∫ t in (0 : ℝ)..1,
        t * Real.normalizedQuadratic (a * x) (a ^ 2) t ^ (((n : ℝ) - 2) / 2)) →
    False)

end Sendov.Classical
