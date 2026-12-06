/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Tao
ReasBook module-path adaptation: Chengliang Tan.
-/

module

public import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.Degrees70To79

/-!
# The batch 70 to 79

`Sendov.Classical.R_le_batch` bounds every `R n α` for `70 ≤ n ≤ 79` by the elementary part and
moment at `n₀ = 70` together with the prefactor at `n₁ = 79`, so one moment and one
certificate serve all ten degrees. The lower degree determines the degree 68 of the certificate.

The proof uses the supplied interval `0 ≤ α ≤ 17` to establish `0 ≤ c 70 α` at the
lower endpoint of the degree range and uses feasibility `c n α ^ 2 ≤ A n α` at the
actual degree `n`.
-/

/- sendov | Sendov.Classical.FiniteRange | HigherDerivativeSendov_2026.Sendov.Classical.FiniteRange.Degree70_79 -/
#check (_root_.Sendov.Classical.B70_79.finite_range :
  ∀ {n : ℕ}, 70 ≤ n → n ≤ 79 → ∀ {α : ℝ}, 0 ≤ α → α ≤ 17 →
    _root_.Sendov.Classical.c n α ^ 2 ≤ _root_.Sendov.Classical.A n α →
      _root_.Sendov.Classical.R n α < 1)
