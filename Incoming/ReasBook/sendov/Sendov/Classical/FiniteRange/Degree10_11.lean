/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Tao
ReasBook module-path adaptation: Chengliang Tan.
-/
module

public import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.LowDegreeBounds

/-!
# The degrees 10 and 11

The batch comparison bounds `R n α` for `10 ≤ n ≤ 11` using the elementary terms and
cubic moment at degree 10 and the prefactor at degree 11. One degree-eight Bernstein
certificate, scaled by `5 ^ 8`, suffices for both degrees.

Feasibility at the actual degree implies `α ≤ 5`. On this interval the lower endpoint
satisfies the sign condition `0 ≤ c 10 α` required by the batch comparison.
-/

public section

namespace Sendov.Classical

/- sendov | Sendov.Classical.FiniteRange | HigherDerivativeSendov_2026.Sendov.Classical.FiniteRange.Degree10_11 -/
#check (_root_.Sendov.Classical.finite_range_ten_eleven :
  ∀ {n : ℕ}, 10 ≤ n → n ≤ 11 → ∀ {α : ℝ},
    0 ≤ α → α ≤ 17 → c n α ^ 2 ≤ A n α → R n α < 1)

namespace B10_11

/-- For `10 ≤ n ≤ 11` and `0 ≤ α ≤ 17`, feasibility at degree `n` gives
the strict bound `R n α < 1`. -/
theorem finite_range {n : ℕ} (h0 : 10 ≤ n) (h1 : n ≤ 11) {α : ℝ}
    (hα : 0 ≤ α) (_hα' : α ≤ 17) (hfeas : c n α ^ 2 ≤ A n α) : R n α < 1 :=
  _root_.Sendov.Classical.finite_range_ten_eleven h0 h1 hα _hα' hfeas

end B10_11

end Sendov.Classical
