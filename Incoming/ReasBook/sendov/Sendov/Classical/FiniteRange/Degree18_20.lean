/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Tao
ReasBook module-path adaptation: Chengliang Tan.
-/
module

public import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.Degrees18To20

/-!
# The batch 18 to 20

`Sendov.Classical.R_le_batch` bounds every `R n α` for `18 ≤ n ≤ 20` using the elementary part
and seventh weighted moment at `n₀ = 18` together with the prefactor at `n₁ = 20`, so one
moment and one certificate serve all three degrees. The lower endpoint sets the certificate's
degree to 16.

Feasibility at the actual degree `n` implies `α ≤ M n / 2 ≤ 19 / 2`. On `0 ≤ α ≤ 19 / 2`,
the lower-endpoint coefficient `c 18 α` is nonnegative, as required by the batch comparison.
For the residual polynomial `P`, the scaled Bernstein certificate expresses `19 ^ 16 * P α`
as a positive linear combination of `α ^ j * (19 - 2 * α) ^ (16 - j)`, giving strict
positivity on the entire closed interval.
-/

/- sendov | Sendov.Classical.FiniteRange | HigherDerivativeSendov_2026.Sendov.Classical.FiniteRange.Degree18_20
Terence Tao's batch certificate for degrees 18 through 20, with module-path adaptation by
Chengliang Tan.
-/
#check (_root_.Sendov.Classical.B18_20.finite_range :
  ∀ {n : ℕ}, 18 ≤ n → n ≤ 20 → ∀ {α : ℝ}, 0 ≤ α → α ≤ 17 →
    Sendov.Classical.c n α ^ 2 ≤ Sendov.Classical.A n α → Sendov.Classical.R n α < 1)
