/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Tao
ReasBook module-path adaptation: Chengliang Tan.
-/
module

public import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.Degrees52To53

/-!
# The batch 52 to 53

`Sendov.Classical.R_le_batch` bounds each `R n α` for `52 ≤ n ≤ 53` using the elementary
terms and weighted 24th moment at degree 52 and the prefactor at degree 53. A single
degree-50 positivity certificate therefore serves both degrees.

The comparison uses `0 ≤ c 52 α`, which follows from `0 ≤ α ≤ 17`, together with feasibility
at `n`. Feasibility gives nonnegativity of `Q n α` on `[0, 1]`, and monotonicity in the
degree gives `Q n α t ≤ Q 52 α t` there, so the degree-52 quadratic is nonnegative as well.
-/

/- sendov | Sendov.Classical.FiniteRange | HigherDerivativeSendov_2026.Sendov.Classical.FiniteRange.Degree52_53 -/
#check (_root_.Sendov.Classical.B52_53.finite_range :
  ∀ {n : ℕ}, 52 ≤ n → n ≤ 53 → ∀ {α : ℝ}, 0 ≤ α → α ≤ 17 →
    Sendov.Classical.c n α ^ 2 ≤ Sendov.Classical.A n α → Sendov.Classical.R n α < 1)
