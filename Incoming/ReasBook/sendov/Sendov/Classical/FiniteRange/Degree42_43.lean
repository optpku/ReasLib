/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Tao
ReasBook module-path adaptation: Chengliang Tan.
-/
module

public import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.Degree42To43

/-!
# The batch 42 to 43

Terence Tao's proof uses the elementary terms and moment at degree 42 with the prefactor
at degree 43. The batch comparison uses nonnegativity of `c 42 α`, which follows from
`0 ≤ α ≤ 17`, and feasibility `c n α ^ 2 ≤ A n α` at the input degree. The degree-42
moment determines the degree-40 certificate, whose positivity uses the given bound `α ≤ 17`.
-/

/- sendov | Sendov.Classical.FiniteRange | HigherDerivativeSendov_2026.Sendov.Classical.FiniteRange.Degree42_43
Terence Tao's strict bound for degrees 42 and 43. -/
#check (_root_.Sendov.Classical.finite_range_42_43 :
  ∀ {n : ℕ}, 42 ≤ n → n ≤ 43 → ∀ {α : ℝ}, 0 ≤ α → α ≤ 17 →
    Sendov.Classical.c n α ^ 2 ≤ Sendov.Classical.A n α → Sendov.Classical.R n α < 1)

namespace Sendov.Classical.B42_43

/-- The classical Sendov bound is strictly below one for degrees 42 and 43 when
`0 ≤ α ≤ 17` and the feasibility inequality holds at degree `n`. -/
public theorem finite_range {n : ℕ} (h0 : 42 ≤ n) (h1 : n ≤ 43) {α : ℝ}
    (hα : 0 ≤ α) (hα' : α ≤ 17) (hfeas : c n α ^ 2 ≤ A n α) : R n α < 1 :=
  Sendov.Classical.finite_range_42_43 h0 h1 hα hα' hfeas

end Sendov.Classical.B42_43
