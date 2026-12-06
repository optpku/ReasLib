/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Tao
ReasBook module-path adaptation: Chengliang Tan.
-/
module

public import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.EvenMomentBounds

/-!
# The batch 20 to 22

`Sendov.Classical.R_le_batch` bounds `R n α` for `20 ≤ n ≤ 22` using the elementary terms
and eighth weighted moment at degree 20 together with the prefactor at degree 22.
One moment and one degree-18 certificate serve all three degrees.

Feasibility at `n` gives the sharper cap `α ≤ 21 / 2`. On this interval
`c 20 α` is nonnegative, giving the lower-endpoint sign required by the batch comparison.
The Bernstein identity expands `21 ^ 18 * P α` in terms of
`α^j * (21 - 2 * α)^(18 - j)` with positive coefficients.
-/

/- sendov | Sendov.Classical.FiniteRange | HigherDerivativeSendov_2026.Sendov.Classical.FiniteRange.Degree20_22
The classical Sendov reduction for the batch of degrees 20 through 22.
-/
#check (_root_.Sendov.Classical.finite_range_20_to_22 :
  ∀ {n : ℕ}, 20 ≤ n → n ≤ 22 → ∀ {α : ℝ}, 0 ≤ α → α ≤ 17 →
    Sendov.Classical.c n α ^ 2 ≤ Sendov.Classical.A n α → Sendov.Classical.R n α < 1)

namespace Sendov.Classical.B20_22

/-- The classical Sendov bound is strictly below one for degrees 20 through 22
when the parameter lies in `[0, 17]` and satisfies feasibility. -/
public theorem finite_range {n : ℕ} (h0 : 20 ≤ n) (h1 : n ≤ 22) {α : ℝ}
    (hα : 0 ≤ α) (_hα' : α ≤ 17) (hfeas : c n α ^ 2 ≤ A n α) : R n α < 1 :=
  Sendov.Classical.finite_range_20_to_22 h0 h1 hα _hα' hfeas

end Sendov.Classical.B20_22
