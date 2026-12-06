/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Tao
ReasBook module-path adaptation: Chengliang Tan.
-/
module

public import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.Degrees80To100

/-!
# The batch 80 to 100

`Sendov.Classical.R_le_batch` bounds every `R n α` for `80 ≤ n ≤ 100` by the elementary part and
moment at `n₀ = 80` together with the prefactor at `n₁ = 100`, so one moment and one
certificate serve all 21 degrees. The certificate has degree 78, set by `n₀`.

The bounds `0 ≤ α ≤ 17` give the nonnegativity of `c 80 α` needed at the lower
endpoint. Feasibility `c n α ^ 2 ≤ A n α` is assumed at the input degree `n`.
-/

/- sendov | Sendov.Classical.FiniteRange | HigherDerivativeSendov_2026.Sendov.Classical.FiniteRange.Degree80_100 -/
#check (_root_.Sendov.Classical.finite_range_80_to_100 :
  ∀ {n : ℕ}, 80 ≤ n → n ≤ 100 → ∀ {α : ℝ}, 0 ≤ α → α ≤ 17 →
    Sendov.Classical.c n α ^ 2 ≤ Sendov.Classical.A n α → Sendov.Classical.R n α < 1)

namespace Sendov.Classical.B80_100

/-- For `80 ≤ n ≤ 100` and `0 ≤ α ≤ 17`, feasibility `c n α ^ 2 ≤ A n α`
implies `R n α < 1`. -/
public theorem finite_range {n : ℕ} (h0 : 80 ≤ n) (h1 : n ≤ 100) {α : ℝ}
    (hα : 0 ≤ α) (hα' : α ≤ 17) (hfeas : c n α ^ 2 ≤ A n α) : R n α < 1 :=
  Sendov.Classical.finite_range_80_to_100 h0 h1 hα hα' hfeas

end Sendov.Classical.B80_100
