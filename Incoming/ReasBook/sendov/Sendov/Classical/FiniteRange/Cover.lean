/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Tao
ReasBook module-path adaptation: Chengliang Tan.
-/
module

public import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.FiniteDegreeBound

/-!
# The finite range `5 ≤ n ≤ 100`

The original challenge asks that the right-hand side `R n α` of equation `stat` be strictly
less than one for `5 ≤ n ≤ 97` and `0 ≤ α ≤ 17`, subject to `c n α ^ 2 ≤ A n α`.
Consequently `1 ≤ R n α` is infeasible in that range. The finite certification extends
through degree 100 so that it meets the large-degree argument starting at degree 101.
-/

/- sendov | Sendov.Classical.FiniteRange | HigherDerivativeSendov_2026.Sendov.Classical.FiniteRange.Cover -/
#check (_root_.Sendov.Classical.finite_range :
  ∀ (n : ℕ) (α : ℝ), 5 ≤ n → n ≤ 97 → 0 ≤ α → α ≤ 17 →
    Sendov.Classical.c n α ^ 2 ≤ Sendov.Classical.A n α → Sendov.Classical.R n α < 1)

#check (_root_.Sendov.Classical.finite_range_le_100 :
  ∀ {α : ℝ} {n : ℕ}, 5 ≤ n → n ≤ 100 → 0 ≤ α → α ≤ 17 →
    Sendov.Classical.c n α ^ 2 ≤ Sendov.Classical.A n α → Sendov.Classical.R n α < 1)

#check (_root_.Sendov.Classical.finite_range_contradiction :
  ∀ (n : ℕ) (α : ℝ), 5 ≤ n → n ≤ 97 → 0 ≤ α → α ≤ 17 →
    Sendov.Classical.c n α ^ 2 ≤ Sendov.Classical.A n α → 1 ≤ Sendov.Classical.R n α → False)
