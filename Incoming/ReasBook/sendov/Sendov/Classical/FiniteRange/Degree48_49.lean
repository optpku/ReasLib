/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Tao
ReasBook module-path adaptation: Chengliang Tan.
-/
module

public import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.PackedBatchBounds

/-!
# The batch 48 to 49

`Sendov.Classical.R_le_batch` bounds every `R n α` for `48 ≤ n ≤ 49` by the elementary part
and the weighted 22nd moment at degree 48 together with the prefactor at degree 49.
The packed moment and the degree-46 Bernstein certificate serve both degrees.
The certificate degree is determined by the lower endpoint.

The comparison uses feasibility `c n α ^ 2 ≤ A n α` at the input degree. At the lower
endpoint it uses the sign `0 ≤ c 48 α`, proved throughout `0 ≤ α ≤ 17`.
-/

/- sendov | Sendov.Classical.FiniteRange | HigherDerivativeSendov_2026.Sendov.Classical.FiniteRange.Degree48_49 -/
#check (_root_.Sendov.Classical.B48_49.finite_range :
  ∀ {n : ℕ}, 48 ≤ n → n ≤ 49 → ∀ {α : ℝ}, 0 ≤ α → α ≤ 17 →
    Sendov.Classical.c n α ^ 2 ≤ Sendov.Classical.A n α → Sendov.Classical.R n α < 1)
