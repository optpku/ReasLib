/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Tao
ReasBook module-path adaptation: Chengliang Tan.
-/
module

public import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.Degrees54To55

/-!
# The batch 54 to 55

`Sendov.Classical.R_le_batch` bounds every `R n α` for `54 ≤ n ≤ 55` by the elementary part and
moment at `n₀ = 54` together with the prefactor at `n₁ = 55`, so one moment and one
certificate serve all 2 degrees.  The certificate has degree 52, set by `n₀` rather
than `n₁`.

The batch comparison uses nonnegativity of `c 54 α` on `[0, 17]` and feasibility at the
actual degree `n`. Feasibility propagates *upward* in `n`, since `A - c²` increases with
`n`, so feasibility at `n` does not imply it at the lower endpoint. An alternate argument
for the lower endpoint is that for degrees at least 36, `0 ≤ α ≤ 17` already gives feasibility.
-/

/- sendov | Sendov.Classical.FiniteRange | HigherDerivativeSendov_2026.Sendov.Classical.FiniteRange.Degree54_55
Terence Tao's degree-54 and degree-55 batch certificate, with module-path adaptation by
Chengliang Tan.
-/
#check (_root_.Sendov.Classical.B54_55.finite_range :
  ∀ {n : ℕ}, 54 ≤ n → n ≤ 55 → ∀ {α : ℝ}, 0 ≤ α → α ≤ 17 →
    Sendov.Classical.c n α ^ 2 ≤ Sendov.Classical.A n α → Sendov.Classical.R n α < 1)
