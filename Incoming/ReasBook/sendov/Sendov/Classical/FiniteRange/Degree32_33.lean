/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Tao
ReasBook module-path adaptation: Chengliang Tan.
-/
module

public import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.FiniteRange

/-!
# The batch 32 to 33

`Sendov.Classical.R_le_batch` combines the elementary terms and moment at
`n₀ = 32` with the prefactor at `n₁ = 33`, so one moment and one certificate
serve both degrees. The certificate has degree 30, set by `n₀`.

Feasibility at the tested degree gives `α ≤ 16`. The proof establishes
`0 ≤ c 32 α` on this range, as required at the lower endpoint of the batch.
Feasibility propagates upward in degree, so feasibility at the tested degree
cannot be used to infer it at degree 32.
-/

/- sendov | Sendov.Classical.FiniteRange | HigherDerivativeSendov_2026.Sendov.Classical.FiniteRange.Degree32_33 -/
#check (_root_.Sendov.Classical.B32_33.finite_range :
  ∀ {n : ℕ}, 32 ≤ n → n ≤ 33 → ∀ {α : ℝ}, 0 ≤ α → α ≤ 17 →
    Sendov.Classical.c n α ^ 2 ≤ Sendov.Classical.A n α → Sendov.Classical.R n α < 1)
