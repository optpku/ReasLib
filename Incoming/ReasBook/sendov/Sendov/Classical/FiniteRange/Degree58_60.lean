/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Tao
ReasBook module-path adaptation: Chengliang Tan.
-/

module

public import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.Degrees58To60

/-!
# The batch 58 to 60

`Sendov.Classical.R_le_batch` combines the elementary terms and 27th weighted moment at
degree 58 with the prefactor at degree 60, so one degree-56 Bernstein certificate serves all
three degrees. The comparison uses `0 ≤ c 58 α`, which follows from `0 ≤ α ≤ 17`, and
feasibility at the working degree `n`. On this degree interval feasibility alone gives
`α ≤ M n / 2 ≤ 59 / 2`, so the bound `α ≤ 17` is used explicitly.
-/

namespace Sendov.Classical

/- sendov | Sendov.Classical.FiniteRange | HigherDerivativeSendov_2026.Sendov.Classical.FiniteRange.Degree58_60
The strict bound for degrees 58 through 60.
-/
#check (_root_.Sendov.Classical.finite_range_58_60 :
  ∀ {n : ℕ}, 58 ≤ n → n ≤ 60 → ∀ {α : ℝ}, 0 ≤ α → α ≤ 17 →
    c n α ^ 2 ≤ A n α → R n α < 1)

namespace B58_60

/-- In degrees 58 through 60, feasibility at `0 ≤ α ≤ 17` implies `R n α < 1`. -/
public theorem finite_range {n : ℕ} (h0 : 58 ≤ n) (h1 : n ≤ 60) {α : ℝ}
    (hα : 0 ≤ α) (_hα' : α ≤ 17) (hfeas : c n α ^ 2 ≤ A n α) : R n α < 1 :=
  Sendov.Classical.finite_range_58_60 h0 h1 hα _hα' hfeas

end B58_60

end Sendov.Classical
