/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Tao
ReasBook module-path adaptation: Chengliang Tan.
-/module

public import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.FiniteRangeBounds

/-!
# The batch 22 to 24

The endpoint comparison uses the elementary terms and the weighted ninth moment at degree 22
and the prefactor at degree 24. Feasibility at the degree `n` gives `α ≤ 23 / 2`,
and nonnegativity of `c 22 α` on this interval supplies the lower-endpoint sign.
A single degree-20 positivity certificate, determined by the lower endpoint, covers all three degrees.
-/

/- sendov | Sendov.Classical.FiniteRange | HigherDerivativeSendov_2026.Sendov.Classical.FiniteRange.Degree22_24
Terence Tao's strict bound for the batch of degrees 22 through 24. -/
#check (_root_.Sendov.Classical.B22_24.finite_range :
  ∀ {n : ℕ}, 22 ≤ n → n ≤ 24 → ∀ {α : ℝ}, 0 ≤ α → α ≤ 17 →
    Sendov.Classical.c n α ^ 2 ≤ Sendov.Classical.A n α → Sendov.Classical.R n α < 1)
