/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Tao
ReasBook module-path adaptation: Chengliang Tan.
-/

module

public import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.Degrees56To58

/-!
# The batch 56 to 58

`Sendov.Classical.R_le_batch` bounds every `R n α` for `56 ≤ n ≤ 58` by the elementary part and
moment at `n₀ = 56` together with the prefactor at `n₁ = 58`, so one moment and one
certificate serve all three degrees. The certificate has degree 54, determined by the
lower endpoint `n₀`.

The comparison uses feasibility at `n` and nonnegativity of `c 56 α`. The sign at degree 56
and strict positivity of the residual polynomial both hold on the given interval `0 ≤ α ≤ 17`.
-/

namespace Sendov.Classical

/- sendov | Sendov.Classical.FiniteRange | HigherDerivativeSendov_2026.Sendov.Classical.FiniteRange.Degree56_58
The classical finite-range inequality for degrees 56 through 58, proved by Terence Tao. -/
#check (_root_.Sendov.Classical.finite_range_56_58 :
  ∀ {n : ℕ}, 56 ≤ n → n ≤ 58 → ∀ {α : ℝ},
    0 ≤ α → α ≤ 17 → Sendov.Classical.c n α ^ 2 ≤ Sendov.Classical.A n α →
      Sendov.Classical.R n α < 1)

/-- The strict classical Sendov bound for feasible degrees 56 through 58 and `0 ≤ α ≤ 17`. -/
public theorem B56_58.finite_range {n : ℕ} (h0 : 56 ≤ n) (h1 : n ≤ 58) {α : ℝ}
    (hα : 0 ≤ α) (_hα' : α ≤ 17) (hfeas : c n α ^ 2 ≤ A n α) : R n α < 1 :=
  finite_range_56_58 h0 h1 hα _hα' hfeas

end Sendov.Classical
