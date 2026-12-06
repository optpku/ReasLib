/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Tao
ReasBook module-path adaptation: Chengliang Tan.
-/
module

public import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.Degrees64To69

/- sendov | Sendov.Classical.FiniteRange | HigherDerivativeSendov_2026.Sendov.Classical.FiniteRange.Degree64_69
Terence Tao's bound combines the elementary part and thirtieth weighted moment at degree 64
with the prefactor at degree 69. Nonnegativity of `c 64 α` on `[0, 17]` and feasibility at
the actual degree allow one degree-62 Bernstein certificate to cover all six degrees.
-/
#check (_root_.Sendov.Classical.finite_range_64_69 :
  ∀ {n : ℕ}, 64 ≤ n → n ≤ 69 → ∀ {α : ℝ}, 0 ≤ α → α ≤ 17 →
    Sendov.Classical.c n α ^ 2 ≤ Sendov.Classical.A n α → Sendov.Classical.R n α < 1)

namespace Sendov.Classical.B64_69

public theorem finite_range {n : ℕ} (h0 : 64 ≤ n) (h1 : n ≤ 69) {α : ℝ}
    (hα : 0 ≤ α) (hα' : α ≤ 17) (hfeas : c n α ^ 2 ≤ A n α) : R n α < 1 :=
  Sendov.Classical.finite_range_64_69 h0 h1 hα hα' hfeas

end Sendov.Classical.B64_69
