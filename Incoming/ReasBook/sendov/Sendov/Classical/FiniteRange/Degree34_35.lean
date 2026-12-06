/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Tao
ReasBook module-path adaptation: Chengliang Tan.
-/

module

public import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.Degrees34To35

/-!
# The classical Sendov batch from degree 34 to degree 35

Terence Tao's bound uses the degree-34 moment, the degree-35 prefactor, and a degree-32
certificate. The comparison uses nonnegativity of `c 34 α` on `[0, 17]` and feasibility at
the target degree.
-/

namespace Sendov.Classical

/- sendov | Sendov.Classical.FiniteRange | HigherDerivativeSendov_2026.Sendov.Classical.FiniteRange.Degree34_35
The strict classical Sendov bound for degrees 34 and 35. -/
#check (_root_.Sendov.Classical.finite_range_34_35 :
  ∀ {n : ℕ}, 34 ≤ n → n ≤ 35 → ∀ {α : ℝ}, 0 ≤ α → α ≤ 17 → c n α ^ 2 ≤ A n α → R n α < 1)

namespace B34_35

/-- For degrees 34 and 35 and parameters in `[0, 17]`, feasibility implies `R n α < 1`. -/
public theorem finite_range {n : ℕ} (h0 : 34 ≤ n) (h1 : n ≤ 35) {α : ℝ}
    (hα : 0 ≤ α) (_hα' : α ≤ 17) (hfeas : c n α ^ 2 ≤ A n α) : R n α < 1 :=
  finite_range_34_35 h0 h1 hα _hα' hfeas

end B34_35

end Sendov.Classical
