/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Tao
ReasBook module-path adaptation: Chengliang Tan.
-/
module

public import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.FiniteRangeBounds

/-!
# The batch 50 to 51

The endpoint comparison bounds `R n α` for `50 ≤ n ≤ 51` using the elementary terms and
weighted twenty-third moment at degree 50 and the prefactor at degree 51. The lower endpoint
determines the degree-48 Bernstein certificate for both degrees. The comparison uses
`0 ≤ c 50 α` on `[0, 17]` and the feasibility hypothesis `c n α ^ 2 ≤ A n α` at degree `n`.
-/

/- sendov | Sendov.Classical.FiniteRange | HigherDerivativeSendov_2026.Sendov.Classical.FiniteRange.Degree50_51
The strict finite-range bound for degrees 50 and 51.
-/
#check (_root_.Sendov.Classical.B50_51.finite_range :
  ∀ {n : ℕ}, 50 ≤ n → n ≤ 51 → ∀ {α : ℝ}, 0 ≤ α → α ≤ 17 →
    Sendov.Classical.c n α ^ 2 ≤ Sendov.Classical.A n α → Sendov.Classical.R n α < 1)
