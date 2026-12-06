/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Tao
ReasBook module-path adaptation: Chengliang Tan.
-/
module

public import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.Degrees28To29

/-!
# The batch 28 to 29

The strict classical Sendov bound on degrees 28 and 29 uses the twelfth moment at
degree 28 and the prefactor at degree 29.
-/

/- sendov | Sendov.Classical.FiniteRange | HigherDerivativeSendov_2026.Sendov.Classical.FiniteRange.Degree28_29 -/
#check (_root_.Sendov.Classical.finite_range_28_29 :
  ∀ {n : ℕ}, 28 ≤ n → n ≤ 29 → ∀ {α : ℝ}, 0 ≤ α → α ≤ 17 →
    Sendov.Classical.c n α ^ 2 ≤ Sendov.Classical.A n α → Sendov.Classical.R n α < 1)

namespace Sendov.Classical.B28_29

/-- For degrees 28 and 29 and parameters in `[0, 17]`, feasibility implies `R n α < 1`. -/
public theorem finite_range {n : ℕ} (h0 : 28 ≤ n) (h1 : n ≤ 29) {α : ℝ}
    (hα : 0 ≤ α) (_hα' : α ≤ 17) (hfeas : c n α ^ 2 ≤ A n α) : R n α < 1 :=
  Sendov.Classical.finite_range_28_29 h0 h1 hα _hα' hfeas

end Sendov.Classical.B28_29
