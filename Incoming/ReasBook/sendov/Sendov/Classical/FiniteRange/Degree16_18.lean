/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Tao
ReasBook module-path adaptation: Chengliang Tan.
-/
module

public import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.PackedBatchBounds

/-!
# The batch 16 to 18

The batch comparison uses the lower-end sign condition `0 ≤ c 16 α`, the
sixth moment `∫ t in (0 : ℝ)..1, t ^ 3 * Q 16 α t ^ 6`, and the prefactor at
degree 18. Feasibility at the input degree yields `α ≤ 17 / 2`, which gives
the lower-end sign and the interval for the degree-14 positivity certificate.
-/

/- sendov | Sendov.Classical.FiniteRange | HigherDerivativeSendov_2026.Sendov.Classical.FiniteRange.Degree16_18 -/
#check (_root_.Sendov.Classical.B16_18.finite_range :
  ∀ {n : ℕ}, 16 ≤ n → n ≤ 18 → ∀ {α : ℝ}, 0 ≤ α → α ≤ 17 →
    Sendov.Classical.c n α ^ 2 ≤ Sendov.Classical.A n α → Sendov.Classical.R n α < 1)
