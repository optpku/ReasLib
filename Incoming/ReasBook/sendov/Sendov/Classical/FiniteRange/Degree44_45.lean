/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Tao
ReasBook module-path adaptation: Chengliang Tan.
-/
module

public import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.PackedBatchBounds

/-!
# The classical Sendov bound for degrees 44 to 45

The batch comparison uses the nonnegative sign of `c 44 α` on `0 ≤ α ≤ 17` and
feasibility `c n α ^ 2 ≤ A n α` at the input degree. It uses the elementary part
and weighted twentieth moment at degree 44 and the prefactor at degree 45.
A degree-42 Bernstein identity gives a strictly positive gap below one throughout
the parameter interval, with a positive Bernstein term at each endpoint.
-/

/- sendov | Sendov.Classical.FiniteRange | HigherDerivativeSendov_2026.Sendov.Classical.FiniteRange.Degree44_45 -/
#check (_root_.Sendov.Classical.B44_45.finite_range :
  ∀ {n : ℕ}, 44 ≤ n → n ≤ 45 → ∀ {α : ℝ}, 0 ≤ α → α ≤ 17 →
    Sendov.Classical.c n α ^ 2 ≤ Sendov.Classical.A n α → Sendov.Classical.R n α < 1)
