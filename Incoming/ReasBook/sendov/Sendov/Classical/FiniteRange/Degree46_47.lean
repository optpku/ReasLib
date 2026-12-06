/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Tao
ReasBook module-path adaptation: Chengliang Tan.
-/
module

public import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.PackedBounds

/-!
# The batch 46 to 47

`Sendov.Classical.R_le_batch` bounds every `R n α` for `46 ≤ n ≤ 47` by the elementary part and
moment at `n₀ = 46` together with the prefactor at `n₁ = 47`, so one moment and one
certificate serve both degrees. The certificate has degree 44, set by `n₀` rather
than `n₁`.

The lower endpoint requires `0 ≤ c 46 α`, which follows from `0 ≤ α ≤ 17`.
The comparison uses feasibility `c n α ^ 2 ≤ A n α` at the degree `n` being bounded.
Feasibility gives the uniform upper bound `α ≤ 23` in this batch, and the certificate
uses the hypothesis `α ≤ 17`.
-/

namespace Sendov.Classical

/- sendov | Sendov.Classical.FiniteRange | HigherDerivativeSendov_2026.Sendov.Classical.FiniteRange.Degree46_47
Terence Tao's bound for the batch from degree 46 to degree 47. -/
#check (_root_.Sendov.Classical.finite_range_46_47 :
  ∀ {n : ℕ}, 46 ≤ n → n ≤ 47 → ∀ {α : ℝ}, 0 ≤ α → α ≤ 17 → c n α ^ 2 ≤ A n α → R n α < 1)

/-- The classical Sendov reduction satisfies `R n α < 1` for `46 ≤ n ≤ 47`,
`0 ≤ α ≤ 17`, and `c n α ^ 2 ≤ A n α`. -/
public theorem B46_47.finite_range {n : ℕ} (h0 : 46 ≤ n) (h1 : n ≤ 47) {α : ℝ}
    (hα : 0 ≤ α) (hα' : α ≤ 17) (hfeas : c n α ^ 2 ≤ A n α) : R n α < 1 :=
  Sendov.Classical.finite_range_46_47 h0 h1 hα hα' hfeas

end Sendov.Classical
