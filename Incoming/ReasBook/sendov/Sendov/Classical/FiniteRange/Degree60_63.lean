/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Tao
ReasBook module-path adaptation: Chengliang Tan.
-/
module

public import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.Degrees60To63

/-!
# The batch 60 to 63

`Sendov.Classical.R_le_batch` uses the elementary part and weighted twenty-eighth moment at
degree 60 and the prefactor at degree 63. The comparison requires `0 ≤ c 60 α`, proved from
`0 ≤ α ≤ 17`, and uses feasibility `c n α ^ 2 ≤ A n α` at the actual degree.
Feasibility propagates upward with degree. The ambient upper bound `α ≤ 17` gives the
interval for the degree-58 Bernstein certificate, whose degree is set by the lower endpoint.
-/

/- sendov | Sendov.Classical.FiniteRange | HigherDerivativeSendov_2026.Sendov.Classical.FiniteRange.Degree60_63
Terence Tao's strict numerical bound for the classical Sendov reduction in degrees 60 through 63. -/
#check (_root_.Sendov.Classical.finite_range_60_63 :
  ∀ {n : ℕ}, 60 ≤ n → n ≤ 63 → ∀ {α : ℝ}, 0 ≤ α → α ≤ 17 →
    Sendov.Classical.c n α ^ 2 ≤ Sendov.Classical.A n α → Sendov.Classical.R n α < 1)

namespace Sendov.Classical.B60_63

/-- For `60 ≤ n ≤ 63` and `0 ≤ α ≤ 17`, feasibility implies `R n α < 1`. -/
public theorem finite_range {n : ℕ} (h0 : 60 ≤ n) (h1 : n ≤ 63) {α : ℝ}
    (hα : 0 ≤ α) (hα' : α ≤ 17) (hfeas : c n α ^ 2 ≤ A n α) : R n α < 1 :=
  Sendov.Classical.finite_range_60_63 h0 h1 hα hα' hfeas

end Sendov.Classical.B60_63
