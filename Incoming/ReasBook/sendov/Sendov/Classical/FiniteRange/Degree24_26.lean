/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Tao
ReasBook module-path adaptation: Chengliang Tan.
-/
module

public import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.PackedDegreeBounds

/-!
# The batch 24 to 26

`Sendov.Classical.R_le_batch` combines the elementary bound and the order-10 moment at
degree 24 with the prefactor at degree 26. A single degree-22 certificate gives the
strict bound for all three degrees.

Feasibility at the input degree `n` gives `α ≤ M n / 2 ≤ 25 / 2`. The comparison
uses the resulting nonnegativity of `c 24 α` at the lower endpoint.
-/

namespace Sendov.Classical

/- sendov | Sendov.Classical.FiniteRange | HigherDerivativeSendov_2026.Sendov.Classical.FiniteRange.Degree24_26
Classical Sendov bound for degrees 24 through 26. -/
#check (_root_.Sendov.Classical.finite_range_24_26 :
  ∀ {n : ℕ}, 24 ≤ n → n ≤ 26 → ∀ {α : ℝ},
    0 ≤ α → α ≤ 17 → c n α ^ 2 ≤ A n α → R n α < 1)

/-- For `24 ≤ n ≤ 26` and `0 ≤ α ≤ 17`, feasibility `c n α ^ 2 ≤ A n α`
implies `R n α < 1`. -/
public theorem B24_26.finite_range {n : ℕ} (h0 : 24 ≤ n) (h1 : n ≤ 26) {α : ℝ}
    (hα : 0 ≤ α) (_hα' : α ≤ 17) (hfeas : c n α ^ 2 ≤ A n α) : R n α < 1 :=
  Sendov.Classical.finite_range_24_26 h0 h1 hα _hα' hfeas

end Sendov.Classical
