/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Tao
ReasBook module-path adaptation: Chengliang Tan.
-/
module

public import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.Degrees8To9

/-!
# The degrees 8 and 9

The batch comparison bounds `R n α` for `8 ≤ n ≤ 9` using the elementary terms and
second moment at degree 8 and the prefactor at degree 9. One degree-six Bernstein
certificate suffices for both degrees. The scaled residual `4 ^ 6 * P α` is a positive
linear combination of `α ^ j * (4 - α) ^ (6 - j)` for `0 ≤ j ≤ 6`.

Feasibility at the actual degree gives `α ≤ M n / 2 ≤ 4`. On the resulting interval
`[0, 4]`, the lower endpoint satisfies `0 ≤ c 8 α`, as required by the batch comparison.
-/

public section

namespace Sendov.Classical

/- sendov | Sendov.Classical.FiniteRange | HigherDerivativeSendov_2026.Sendov.Classical.FiniteRange.Degree8_9 -/
#check (_root_.Sendov.Classical.finite_range_eight_nine :
  ∀ {n : ℕ}, 8 ≤ n → n ≤ 9 → ∀ {α : ℝ},
    0 ≤ α → α ≤ 17 → c n α ^ 2 ≤ A n α → R n α < 1)

namespace B8_9

/-- For `8 ≤ n ≤ 9` and `0 ≤ α ≤ 17`, feasibility at degree `n` gives
the strict bound `R n α < 1`. -/
theorem finite_range {n : ℕ} (h0 : 8 ≤ n) (h1 : n ≤ 9) {α : ℝ}
    (hα : 0 ≤ α) (_hα' : α ≤ 17) (hfeas : c n α ^ 2 ≤ A n α) : R n α < 1 :=
  _root_.Sendov.Classical.finite_range_eight_nine h0 h1 hα _hα' hfeas

end B8_9

end Sendov.Classical
