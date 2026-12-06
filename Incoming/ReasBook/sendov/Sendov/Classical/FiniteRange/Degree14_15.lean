/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Tao
ReasBook module-path adaptation: Chengliang Tan.
-/
module

public import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.LowDegreeBounds

/-!
# The batch 14 to 15

The batch comparison `Sendov.Classical.R_le_batch` uses the fifth moment at
degree 14 and the prefactor at degree 15.
Feasibility at the actual degree implies `α ≤ M n / 2 ≤ 7`. An explicit estimate
gives `0 ≤ c 14 α` on this interval, supplying the lower-endpoint sign for the
batch comparison. The degree-twelve Bernstein certificate scales the gap
numerator by `7 ^ 12` to prove strict positivity on `[0, 7]`.
-/

public section

namespace Sendov.Classical

/- sendov | Sendov.Classical.FiniteRange | HigherDerivativeSendov_2026.Sendov.Classical.FiniteRange.Degree14_15 -/
#check (_root_.Sendov.Classical.finite_range_fourteen_fifteen :
  ∀ {n : ℕ}, 14 ≤ n → n ≤ 15 → ∀ {α : ℝ}, 0 ≤ α → α ≤ 17 →
    c n α ^ 2 ≤ A n α → R n α < 1)

namespace B14_15

/-- For `14 ≤ n ≤ 15` and `0 ≤ α ≤ 17`, feasibility `c n α ^ 2 ≤ A n α`
implies that the classical Sendov numerical bound `R n α` is strictly less than one. -/
theorem finite_range {n : ℕ} (h0 : 14 ≤ n) (h1 : n ≤ 15) {α : ℝ}
    (hα : 0 ≤ α) (_hα' : α ≤ 17) (hfeas : c n α ^ 2 ≤ A n α) : R n α < 1 :=
  finite_range_fourteen_fifteen h0 h1 hα _hα' hfeas

end B14_15

end Sendov.Classical
