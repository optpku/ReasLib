/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Tao
ReasBook module-path adaptation: Chengliang Tan.
-/
module

public import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.PackedDegreeBounds

/-!
# The batch 40 to 41

Terence Tao's certificate uses the elementary terms and order-18 moment at degree 40
and the prefactor at degree 41, so one degree-38 residual suffices for both degrees.
The interval `0 ≤ α ≤ 17` gives the lower-endpoint sign `0 ≤ c 40 α`. The batch comparison
uses this sign together with feasibility `c n α ^ 2 ≤ A n α` at the input degree `n`.
-/

namespace Sendov.Classical.B40_41

/-- For degrees `40 ≤ n ≤ 41` and parameters `0 ≤ α ≤ 17`, feasibility at `n`
implies `R n α < 1`. -/
public theorem finite_range {n : ℕ} (h0 : 40 ≤ n) (h1 : n ≤ 41) {α : ℝ}
    (hα : 0 ≤ α) (_hα' : α ≤ 17) (hfeas : c n α ^ 2 ≤ A n α) : R n α < 1 :=
  Sendov.Classical.finite_range_40_41 h0 h1 hα _hα' hfeas

end Sendov.Classical.B40_41

/- sendov | Sendov.Classical.FiniteRange | HigherDerivativeSendov_2026.Sendov.Classical.FiniteRange.Degree40_41 -/
#check (_root_.Sendov.Classical.finite_range_40_41 :
  ∀ {n : ℕ}, 40 ≤ n → n ≤ 41 → ∀ {α : ℝ}, 0 ≤ α → α ≤ 17 →
    Sendov.Classical.c n α ^ 2 ≤ Sendov.Classical.A n α → Sendov.Classical.R n α < 1)
