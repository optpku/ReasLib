/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Tao
ReasBook module-path adaptation: Chengliang Tan.
-/
module

public import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.DegreeSix

/-!
# The batch 6 to 6

The batch comparison `Sendov.Classical.R_le_batch` uses the elementary terms,
the first weighted moment, and the prefactor at degree six.
Feasibility implies `α ≤ M 6 / 2 = 5 / 2`. On this interval with `0 ≤ α`, the
coefficient `c 6 α = (30 - α - 2 * α ^ 2) / (10 * (3 + α))` is nonnegative,
providing the lower-endpoint sign for the comparison.
The quartic Bernstein certificate scales the gap numerator by `5 ^ 4` and uses
the basis terms `α ^ j * (5 - 2 * α) ^ (4 - j)` for `0 ≤ j ≤ 4` to prove
strict positivity on `[0, 5 / 2]`.
-/

public section

namespace Sendov.Classical

/- sendov | Sendov.Classical.FiniteRange | HigherDerivativeSendov_2026.Sendov.Classical.FiniteRange.Degree6_6 -/
#check (_root_.Sendov.Classical.finite_range_six :
  ∀ {n : ℕ}, 6 ≤ n → n ≤ 6 → ∀ {α : ℝ}, 0 ≤ α → α ≤ 17 →
    c n α ^ 2 ≤ A n α → R n α < 1)

namespace B6_6

/-- For `6 ≤ n ≤ 6` and `0 ≤ α ≤ 17`, the feasibility condition
`c n α ^ 2 ≤ A n α` implies that the classical Sendov numerical bound
`R n α` is strictly less than one. -/
theorem finite_range {n : ℕ} (h0 : 6 ≤ n) (h1 : n ≤ 6) {α : ℝ}
    (hα : 0 ≤ α) (_hα' : α ≤ 17) (hfeas : c n α ^ 2 ≤ A n α) : R n α < 1 :=
  finite_range_six h0 h1 hα _hα' hfeas

end B6_6

end Sendov.Classical
