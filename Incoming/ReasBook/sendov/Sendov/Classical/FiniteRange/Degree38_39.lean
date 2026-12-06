/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Tao
ReasBook module-path adaptation: Chengliang Tan.
-/
module

public import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.FiniteRange

/-!
# The batch 38 to 39

The classical Sendov bound on degrees 38 and 39 uses the moment at degree 38
and the prefactor at degree 39.
-/

/- sendov | Sendov.Classical.FiniteRange | HigherDerivativeSendov_2026.Sendov.Classical.FiniteRange.Degree38_39
Terence Tao's batch argument uses the elementary terms and the moment at degree 38
together with the prefactor at degree 39. The explicit bound `α ≤ 17` implies
`α ≤ M 38 / 2`, so `c 38 α ≥ 0` supplies the coefficient sign premise of
`R_le_batch`. Feasibility is assumed at the tested degree `n`. The same parameter
bound places `α` in the interval of strict positivity of the degree-36 Bernstein
expansion, whose degree comes from the lower endpoint.
-/
#check (_root_.Sendov.Classical.finite_range_38_39 :
  ∀ {n : ℕ}, 38 ≤ n → n ≤ 39 → ∀ {α : ℝ},
    0 ≤ α → α ≤ 17 → Sendov.Classical.c n α ^ 2 ≤ Sendov.Classical.A n α →
      Sendov.Classical.R n α < 1)

namespace Sendov.Classical.B38_39

/-- The classical Sendov bound is strictly less than one for degrees 38 and 39
and parameters in `[0, 17]` satisfying `c n α ^ 2 ≤ A n α`. -/
public theorem finite_range {n : ℕ} (h0 : 38 ≤ n) (h1 : n ≤ 39) {α : ℝ}
    (hα : 0 ≤ α) (_hα' : α ≤ 17) (hfeas : c n α ^ 2 ≤ A n α) : R n α < 1 :=
  finite_range_38_39 h0 h1 hα _hα' hfeas

end Sendov.Classical.B38_39
