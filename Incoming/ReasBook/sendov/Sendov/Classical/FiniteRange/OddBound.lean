/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Tao
ReasBook module-path adaptation: Chengliang Tan.
-/
module

public import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.Moments
import ReasLib.Analysis.SpecialFunctions.HalfIntegerPowers

/-!
# The odd-degree bound

For odd `n ≥ 5` the exponent `(n-4)/2` is the half-integer `k + 1/2` with `k = (n-5)/2`, and
`Sendov.Classical.R` involves a genuine square root.  Writing `Q ^ (k+1/2) = Q ^ k * √Q` and bounding
`√Q` by a tangent line to the square root replaces it by polynomial moments:

  `∫ t in 0..1, t ^ 3 * Q ^ (k+1/2) ≤ ∫ t in 0..1, t ^ 3 * (Q ^ k * (Q/(2w) + w/2))`

for any `w > 0` (`Sendov.Classical.integral_rpow_le`).  This is the only place where `Real.sqrt`
appears; the statement above is already free of it.

The tangent line `√q ≤ q/(2w) + w/2` touches at `q = w²`, so `w` should be chosen near the
values of `Q` that matter.  Taking `w = 1` recovers `2√u ≤ 1 + u`, which is bound `(O)` of
the informal plan and is sharp enough for every odd `n ≥ 7`.  Degree five needs a smaller
`w`: there the relevant values of `Q` are small, `w = 1` overshoots (it gives an upper bound
exceeding `1`, so it proves nothing), and `w = 1/3` works comfortably.  This is what lets
degree five avoid the chord bound and the substitution `α = 3r²/(1-r²)` proposed in the
plan.

Note that only `0 ≤ Q` is needed, never `Q ≤ 1`: the tangent-line inequality is just
`(√q - w)² ≥ 0`.
-/

namespace Sendov.Classical

open MeasureTheory

#check (_root_.Real.sqrt_le_tangent :
  ∀ {q w : ℝ}, 0 ≤ q → 0 < w → Real.sqrt q ≤ q / (2 * w) + w / 2)

#check (_root_.Real.rpow_add_half_le :
  ∀ {q w : ℝ}, 0 ≤ q → ∀ k : ℕ, 0 < w →
    q ^ ((k : ℝ) + 1 / 2) ≤ q ^ k * (q / (2 * w) + w / 2))

/- sendov | Sendov.Classical.FiniteRange | HigherDerivativeSendov_2026.Sendov.Classical.FiniteRange.OddBound -/
#check (_root_.Sendov.Classical.integral_rpow_le :
  ∀ {n : ℕ} {α w : ℝ}, c n α ^ 2 ≤ A n α → ∀ k : ℕ,
    ((n : ℝ) - 4) / 2 = (k : ℝ) + 1 / 2 → 0 < w →
    (∫ t in (0 : ℝ)..1, t ^ 3 * Q n α t ^ (((n : ℝ) - 4) / 2))
      ≤ ∫ t in (0 : ℝ)..1, t ^ 3 * (Q n α t ^ k * (Q n α t / (2 * w) + w / 2)))

end Sendov.Classical
