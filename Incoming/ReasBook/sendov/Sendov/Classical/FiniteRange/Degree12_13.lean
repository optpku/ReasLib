/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Tao
ReasBook module-path adaptation: Chengliang Tan.
-/
module

public import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.Degrees12To13

/-!
# The batch 12 to 13

The batch comparison uses the elementary terms and the fourth moment
`∫ t in (0 : ℝ)..1, t ^ 3 * Q 12 α t ^ 4` at degree 12 together with the prefactor
at degree 13. Feasibility at the input degree gives `α ≤ 6`, so the lower-endpoint
sign condition `0 ≤ c 12 α` follows from nonnegativity on `[0, 6]`.

The fourth moment and the degree-ten certificate serve both degrees. Multiplying
the certificate polynomial by `6 ^ 10` gives a positive combination of Bernstein
terms `α ^ j * (6 - α) ^ (10 - j)` on `[0, 6]`.
-/

/- sendov | Sendov.Classical.FiniteRange | HigherDerivativeSendov_2026.Sendov.Classical.FiniteRange.Degree12_13 -/
#check (_root_.Sendov.Classical.B12_13.finite_range :
  ∀ {n : ℕ}, 12 ≤ n → n ≤ 13 → ∀ {α : ℝ}, 0 ≤ α → α ≤ 17 →
    Sendov.Classical.c n α ^ 2 ≤ Sendov.Classical.A n α → Sendov.Classical.R n α < 1)
